/-
  Kernel.Model — the accounting kernel of the lean-svm perps program.

  These are the exact functions the on-chain entrypoint (`Kernel.Program`) calls.
  `lean-svm` compiles them, unchanged, into the deployed sBPF bytecode, so every
  theorem in `Kernel.Proofs` is a statement about the same definitions that run
  on Solana.

  Everything is `Nat`. lean-svm lowers `Nat` to 64-bit registers and traps
  (aborts the transaction) on any `+` or `*` that would leave 64 bits, so a
  successful on-chain run computes exactly what the `Nat` definition says.
  Every `-` below is guarded by a `≤` check, so `Nat`'s saturating subtraction
  never actually saturates.

  Market (one per account, isolated margin):
    V    lamports the market holds for its claims (the vault)
    Csum sum of all positions' collateral         (senior)
    H    house pool: the counterparty to every trade, pays winners, collects losers
    F    collected trading fees
    oiL / oiS  total long / short notional open

  Position (one per account):
    C collateral · side (0 flat, 1 long, 2 short) · q notional (lamports) · entry price

  Contracts are quanto-linear: a position of notional `q` opened at `entry`
  gains/loses `q · |price − entry| / entry` lamports. The program computes that
  gain/loss with lean-svm's verified `mulDiv64`; the kernel is proven safe for
  ANY gain/loss value, so price math or a bad oracle cannot break solvency.
-/
namespace Kernel

structure Mkt where
  V    : Nat
  Csum : Nat
  H    : Nat
  F    : Nat
  oiL  : Nat
  oiS  : Nat

structure Pos where
  C     : Nat
  side  : Nat
  q     : Nat
  entry : Nat

/-- Lamports the program must move with the operation: into the market, out of it. -/
structure Flow where
  inAmt  : Nat
  outAmt : Nat

structure Params where
  imBps    : Nat   -- initial margin
  mmBps    : Nat   -- maintenance margin
  feeBps   : Nat   -- taker fee on open
  liqBps   : Nat   -- liquidation penalty
  oiCapBps : Nat   -- max open interest per side, as bps of the house pool

/-- `q · bps / 10000`, rounded down. -/
def bpsOf (q bps : Nat) : Nat := q * bps / 10000

def flat : Pos → Pos := fun p => ⟨p.C, 0, 0, 0⟩

/-- Open interest on the position's side. -/
def oiSide (m : Mkt) (p : Pos) : Nat := if p.side = 1 then m.oiL else m.oiS

/-- Open interest of `side` (1 long, anything else short). -/
def oiOf (m : Mkt) (side : Nat) : Nat := if side = 1 then m.oiL else m.oiS

/-- `m` with `q` more open interest on `side`. -/
def oiAdd (m : Mkt) (side q : Nat) : Mkt :=
  if side = 1 then { m with oiL := m.oiL + q } else { m with oiS := m.oiS + q }

/-- `m` with the position's side open interest reduced by its notional. -/
def oiDrop (m : Mkt) (p : Pos) : Mkt :=
  if p.side = 1 then { m with oiL := m.oiL - p.q } else { m with oiS := m.oiS - p.q }

/-! ## Operations. `none` = rejected, nothing changes (the transaction aborts). -/

/-- Trader adds collateral. -/
def deposit (m : Mkt) (p : Pos) (amt : Nat) : Option (Mkt × Pos × Flow) :=
  if 0 < amt then
    some ({ m with V := m.V + amt, Csum := m.Csum + amt }, { p with C := p.C + amt }, ⟨amt, 0⟩)
  else none

/-- Trader takes collateral out. Unrealised gains never count; losses always do.
    What stays must cover the position's initial margin. -/
def withdraw (m : Mkt) (p : Pos) (prm : Params) (amt loss : Nat) : Option (Mkt × Pos × Flow) :=
  if 0 < amt ∧ amt + loss + bpsOf p.q prm.imBps ≤ p.C ∧ p.C ≤ m.Csum ∧ amt ≤ m.V then
    some ({ m with V := m.V - amt, Csum := m.Csum - amt }, { p with C := p.C - amt }, ⟨0, amt⟩)
  else none

/-- Open a position from flat at the oracle price. The fee goes to `F`. Each side's
    open interest is capped by the house pool, and the trader must post initial margin. -/
def openPos (m : Mkt) (p : Pos) (prm : Params) (side q px : Nat) : Option (Mkt × Pos × Flow) :=
  if p.side = 0 ∧ (side = 1 ∨ side = 2) ∧ 0 < q ∧ 0 < px ∧
     bpsOf q prm.feeBps + bpsOf q prm.imBps ≤ p.C ∧ p.C ≤ m.Csum ∧
     (oiOf m side + q) * 10000 ≤ m.H * prm.oiCapBps then
    some (oiAdd { m with Csum := m.Csum - bpsOf q prm.feeBps, F := m.F + bpsOf q prm.feeBps } side q,
          ⟨p.C - bpsOf q prm.feeBps, side, q, px⟩, ⟨0, 0⟩)
  else none

/-- Realise a position against the house pool and go flat.
    A loss is taken from collateral (up to all of it) into `H`.
    A gain is paid from `H`, never more than `H` holds. -/
def settleCore (m : Mkt) (p : Pos) (gain loss : Nat) : Mkt × Pos :=
  let l := min loss p.C
  let g := min gain (m.H + l)
  let m1 := oiDrop m p
  ({ m1 with Csum := m.Csum - l + g, H := m.H + l - g }, ⟨p.C - l + g, 0, 0, 0⟩)

def closePos (m : Mkt) (p : Pos) (gain loss : Nat) : Option (Mkt × Pos × Flow) :=
  if p.side ≠ 0 ∧ p.C ≤ m.Csum ∧ p.q ≤ oiSide m p then
    let r := settleCore m p gain loss
    some (r.1, r.2, ⟨0, 0⟩)
  else none

/-- Anyone may liquidate a position whose equity (gains included) is below maintenance.
    It is closed at the oracle price; the penalty is taken from what is left of its
    collateral: half (rounded down) is paid out to the liquidator, the rest goes to the house pool. -/
def liquidate (m : Mkt) (p : Pos) (prm : Params) (gain loss : Nat) : Option (Mkt × Pos × Flow) :=
  if p.side ≠ 0 ∧ p.C ≤ m.Csum ∧ p.q ≤ oiSide m p ∧
     p.C + gain < loss + bpsOf p.q prm.mmBps then
    let r := settleCore m p gain loss
    let m1 := r.1
    let p1 := r.2
    let pen := min (bpsOf p.q prm.liqBps) p1.C
    let rw := bpsOf pen 5000
    if rw ≤ m1.V then
      some ({ m1 with V := m1.V - rw, Csum := m1.Csum - pen, H := m1.H + (pen - rw) },
            { p1 with C := p1.C - pen }, ⟨0, rw⟩)
    else none
  else none

/-- Admin funds the house pool. -/
def houseDeposit (m : Mkt) (amt : Nat) : Option (Mkt × Flow) :=
  if 0 < amt then some ({ m with V := m.V + amt, H := m.H + amt }, ⟨amt, 0⟩) else none

/-- Admin takes from the house pool, but never below what backs the open-interest cap. -/
def houseWithdraw (m : Mkt) (prm : Params) (amt : Nat) : Option (Mkt × Flow) :=
  if 0 < amt ∧ amt ≤ m.H ∧ amt ≤ m.V ∧
     m.oiL * 10000 ≤ (m.H - amt) * prm.oiCapBps ∧ m.oiS * 10000 ≤ (m.H - amt) * prm.oiCapBps then
    some ({ m with V := m.V - amt, H := m.H - amt }, ⟨0, amt⟩)
  else none

/-- Admin collects fees. -/
def takeFees (m : Mkt) (amt : Nat) : Option (Mkt × Flow) :=
  if 0 < amt ∧ amt ≤ m.F ∧ amt ≤ m.V then
    some ({ m with V := m.V - amt, F := m.F - amt }, ⟨0, amt⟩)
  else none

/-- Margin parameters accepted at market creation. -/
def validParams (prm : Params) : Bool :=
  decide (0 < prm.mmBps ∧ prm.mmBps ≤ prm.imBps ∧ prm.imBps ≤ 10000 ∧ prm.feeBps ≤ 100 ∧
          prm.liqBps ≤ prm.mmBps ∧ 0 < prm.oiCapBps ∧ prm.oiCapBps ≤ 100000)

/-- Gain and loss of a position at `price`, both rounded against the trader
    (gains down, losses up). The program computes the same with lean-svm's `mulDiv64`;
    this `Nat` version is what the differential test checks it against. -/
def pnl (p : Pos) (price : Nat) : Nat × Nat :=
  if p.entry = 0 then (0, 0)
  else if (p.side = 1 ∧ p.entry ≤ price) ∨ (p.side = 2 ∧ price ≤ p.entry) then
    let d := if p.side = 1 then price - p.entry else p.entry - price
    (p.q * d / p.entry, 0)
  else
    let d := if p.side = 1 then p.entry - price else price - p.entry
    (0, (p.q * d + p.entry - 1) / p.entry)

end Kernel
