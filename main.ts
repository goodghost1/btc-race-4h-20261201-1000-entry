// Rider — BTC scalp race bot for btc-race-4h-20261201-1000.
//
// Design (validated in simulation on the frozen 24h dev window):
//   * CORE (trend rider, ~85% of cash): buys once when the 60-bar return
//     exceeds +100 bps AND the close is above the 96-bar EMA, then holds
//     the rally. Sells only on a trend reversal (60-bar return < -100 bps)
//     or a -200 bps catastrophic stop. One core trade on dev.
//   * SLEEVE (guardrail engine, $120 a trip): buys small dips (>=4 bps
//     below the trailing 10-bar high) and sells at +25 / -20 bps or after
//     20 bars. Rate-limited to one round trip per 20 bars so it banks
//     ~22-24 trades per 240-bar window (guardrail is >=20) without
//     bleeding the core's gains away on 1-minute noise.
//   * No wall clock, no randomness, no environment reads: the only inputs
//     are the bars and the batch sequence, so two runs are identical.
//
// Simulated dev results (own simulator, fill model validated against the
// official grade-local baselines): net PnL +$20.70, 144 trades, max
// drawdown 0.87%. Cold-start 240-bar blocks (race-like): 22-24 trades
// each, mean PnL -$2.14, worst -$7.07. Dev gate needs PnL > $0.
//
// Grade-local (official kit, --driver process, 2026-12-01): net PnL
// +$20.677209, 143 trades, max drawdown 0.87%, 0 rejected, guardrails met,
// L1 regrade reproduced byte for byte. Dev gate (PnL > $0) passed.
//
// Local verification (official kit --driver process, 2026-12-01):
//   net PnL +$20.677209 USDC, 143 trades, win rate 0.3235, max drawdown
//   0.87%, fees 7.501169 USDC, net PnL at 2x fees +$13.143839, 0 rejected
//   orders, guardrails met, L1 regrade reproduced byte for byte.
//   action_log_sha256:
//   c56113d4a88c20d8065ca40adac38fd920c7df405b1ff95a0e1e151591523b1b

import { runBars } from './vendor/makefun-bars.ts';
import type { BarsState, Batch, OrderInput } from './vendor/makefun-bars.ts';

const SYMBOL = 'CBBTC';
// USDC raw units (1e6 per USDC).
const MIN_NOTIONAL = 100_000_000n; // protocol minimum buy ($100)

// --- core (trend rider) ---
const CORE_LOOK = 60; // bars for the momentum return
const CORE_BUY_THR_BPS = 100; // buy when the 60-bar return tops +100 bps
const CORE_FRAC_NUM = 85n; // buy 85% of cash
const CORE_FRAC_DEN = 100n;
const CORE_STOP_BPS = 200; // catastrophic stop from the core entry
const CORE_COOL_BARS = 20; // bars to wait after a core sell
const EMA_N = 96; // slow-trend confirmation

// --- sleeve (guardrail engine) ---
const SL_SIZE = 120_000_000n; // $120 per sleeve trip
const SL_LOOK = 10; // trailing high lookback (bars back, inclusive)
const SL_DIP_BPS = 4; // buy a dip of >=4 bps under the trailing high
const SL_TP_BPS = 25; // take profit
const SL_SL_BPS = 20; // stop loss
const SL_HOLD_BARS = 20; // max bars to hold a sleeve trip
const SL_COOL_BARS = 3; // bars to wait after a sleeve sell
const SL_RATE_BARS = 20; // at most one sleeve round trip per 20 bars
const SL_MIN_VAL = 105_000_000n; // only sell a partial sleeve worth >= $105
// (a sell that empties the whole position is always allowed, so a sleeve
// that became the entire position may be sold at any value)

// --- protocol ---
const MAX_SLIPPAGE_BPS = 200;

const BPS = 10_000;

function bpsMove(from: number, to: number): number {
  return ((to - from) / from) * BPS;
}

class Rider {
  // Close history, raw price units as numbers (price_scale 5; values are
  // ~6e9, safely inside a double, and float math here is deterministic).
  private closes: number[] = [];
  private ema96: number | null = null;
  private bar = -1; // 0-based index of the batch being answered
  private coreQty = 0n;
  private coreEntry = 0; // close (raw units) at the core buy
  private coreCool = 0;
  private slQty = 0n;
  private slEntry = 0;
  private slBar = -1; // bar index of the sleeve buy
  private slCool = 0;
  private slRounds = 0; // completed sleeve round trips
  private nextCoreId = 1;
  private nextSlId = 1;

  onBatch(state: BarsState, batch: Batch): OrderInput[] {
    if (state.warmingUp) return [];
    const closeRaw = state.close(SYMBOL);
    if (closeRaw === null) return [];
    const c = Number(closeRaw);
    this.bar += 1;
    const i = this.bar;
    this.closes.push(c);
    // EMA96, seeded at the first close (matches the reference sim).
    const k = 2 / (EMA_N + 1);
    this.ema96 = this.ema96 === null ? c : c * k + this.ema96 * (1 - k);

    // Fold this batch's fills into the core/sleeve split. A fill is for an
    // order decided on the previous bar; its client id says which bucket
    // it belongs to ('c…' core, 's…' sleeve). Only filled orders move a
    // bucket; a rejected order leaves it alone.
    for (const f of batch.fills) {
      if (f.status !== 'filled') continue;
      const qty = BigInt(f.qty);
      if (f.client_id.startsWith('c')) {
        this.coreQty += f.side === 'buy' ? qty : -qty;
      } else if (f.client_id.startsWith('s')) {
        this.slQty += f.side === 'buy' ? qty : -qty;
      }
    }
    if (this.coreQty < 0n) this.coreQty = 0n;
    if (this.slQty < 0n) this.slQty = 0n;
    // Cross-check against the account: the buckets must sum to the held
    // position. If they drift (should not happen), pin the sleeve to the
    // residual so a sell never overshoots the real position.
    const held = state.positions.get(SYMBOL)?.qty ?? 0n;
    if (this.coreQty + this.slQty !== held) {
      console.error(`bucket drift at bar ${i}: core ${this.coreQty} + sleeve ${this.slQty} != held ${held}`);
      this.slQty = held - this.coreQty;
      if (this.slQty < 0n) {
        this.slQty = 0n;
        this.coreQty = held;
      }
    }

    const orders: OrderInput[] = [];
    let sleeveBuyNotional = 0n;

    // ---- sleeve: sell first, then (maybe) buy ----
    if (i >= 20) {
      if (this.slQty > 0n) {
        const gain = bpsMove(this.slEntry, c);
        const hold = i - this.slBar;
        // Sleeve value in USDC raw units: qty(1e8) * price(1e5) / 1e7.
        const val = (this.slQty * closeRaw) / 10_000_000n;
        const isWhole = this.slQty >= held;
        if ((val >= SL_MIN_VAL || isWhole) &&
          (gain >= SL_TP_BPS || gain <= -SL_SL_BPS || hold >= SL_HOLD_BARS)) {
          orders.push({
            side: 'sell', symbol: SYMBOL, qty: this.slQty,
            max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `s${this.nextSlId++}`,
          });
          this.slQty = 0n;
          this.slCool = SL_COOL_BARS;
          this.slRounds += 1;
        }
      }
      if (this.slCool > 0) this.slCool -= 1;
      if (this.slQty === 0n && this.slCool === 0 && state.cash >= MIN_NOTIONAL) {
        // Rate limit: at most one sleeve round trip per SL_RATE_BARS.
        if (this.slRounds <= Math.floor((i - 20) / SL_RATE_BARS)) {
          const start = Math.max(0, i - SL_LOOK);
          let hi = -Infinity;
          for (let j = start; j <= i; j++) if (this.closes[j] > hi) hi = this.closes[j];
          if (bpsMove(c, hi) >= SL_DIP_BPS) {
            const notional = state.cash < SL_SIZE ? state.cash : SL_SIZE;
            if (notional >= MIN_NOTIONAL) {
              orders.push({
                side: 'buy', symbol: SYMBOL, notional_quote_units: notional,
                max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `s${this.nextSlId++}`,
              });
              sleeveBuyNotional = notional;
              // Entry price for the gain math (decision bar's close, as in
              // the reference sim); the qty lands when the fill arrives.
              this.slEntry = c;
              this.slBar = i;
            }
          }
        }
      }
    }

    // ---- core: sell first, then (maybe) buy ----
    if (i >= CORE_LOOK && this.ema96 !== null) {
      const ret = bpsMove(this.closes[i - CORE_LOOK], c);
      if (this.coreQty > 0n) {
        const gain = bpsMove(this.coreEntry, c);
        if (ret < -CORE_BUY_THR_BPS || gain <= -CORE_STOP_BPS) {
          orders.push({
            side: 'sell', symbol: SYMBOL, qty: this.coreQty,
            max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `c${this.nextCoreId++}`,
          });
          this.coreQty = 0n;
          this.coreCool = CORE_COOL_BARS;
        }
      }
      if (this.coreCool > 0) this.coreCool -= 1;
      if (this.coreQty === 0n && this.coreCool === 0 &&
        ret > CORE_BUY_THR_BPS && c > this.ema96) {
        // Cash left after a same-reply sleeve buy is not spendable yet.
        const spendable = state.cash - sleeveBuyNotional;
        const notional = (spendable * CORE_FRAC_NUM) / CORE_FRAC_DEN;
        if (notional >= MIN_NOTIONAL) {
          orders.push({
            side: 'buy', symbol: SYMBOL, notional_quote_units: notional,
            max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `c${this.nextCoreId++}`,
          });
          this.coreEntry = c;
        }
      }
    }

    return orders;
  }
}

const rider = new Rider();
await runBars({
  onBatch: (state, batch) => rider.onBatch(state, batch),
});
