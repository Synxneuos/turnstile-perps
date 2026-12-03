/-
  Kernel.Proofs — safety of the accounting kernel that lean-svm compiles on-chain.

  No `sorry`. `Kernel/Check.lean` prints the axioms of every theorem below.
-/
import Kernel.Model

namespace Kernel

/-! ## Invariants -/

/-- Conservation: the vault holds exactly collateral + house pool + fees. -/
def Cons (m : Mkt) : Prop := m.Csum + m.H + m.F = m.V

/-- Contribution of a position to each side's open interest. -/
def longQ (p : Pos) : Nat := if p.side = 1 then p.q else 0
def shortQ (p : Pos) : Nat := if p.side = 1 then 0 else p.q

/-- A flat position has no notional. -/
def WF (p : Pos) : Prop := p.side = 0 → p.q = 0

/-! ## Per-operation lemmas (hold for ANY argument values) -/

theorem bpsOf_half_le (x : Nat) : bpsOf x 5000 ≤ x := by unfold bpsOf; omega

section local_ops
variable {m m' : Mkt} {p p' : Pos} {f : Flow} {prm : Params}

theorem deposit_safe {amt : Nat} (hc : Cons m) (h : deposit m p amt = some (m', p', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum + p.C = m.Csum + p'.C ∧
    m'.oiL = m.oiL ∧ m'.oiS = m.oiS ∧ p'.side = p.side ∧ p'.q = p.q ∧ p'.C = p.C + amt ∧
    f = ⟨amt, 0⟩ := by
  unfold deposit at h; unfold Cons at *
  split at h <;> simp_all <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> simp <;> omega

theorem withdraw_safe {amt loss : Nat} (hc : Cons m)
    (h : withdraw m p prm amt loss = some (m', p', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum + p.C = m.Csum + p'.C ∧
    m'.oiL = m.oiL ∧ m'.oiS = m.oiS ∧ p'.side = p.side ∧ p'.q = p.q ∧
    p'.C + amt = p.C ∧ f = ⟨0, amt⟩ := by
  unfold withdraw at h; unfold Cons at *
  split at h
  · rename_i hg; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp; omega
  · simp at h

/-- A withdrawal always leaves the position's losses plus its initial margin covered. -/
theorem withdraw_keeps_margin {amt loss : Nat} (h : withdraw m p prm amt loss = some (m', p', f)) :
    loss + bpsOf p.q prm.imBps ≤ p'.C := by
  unfold withdraw at h
  split at h
  · rename_i hg; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp; omega
  · simp at h

theorem openPos_safe {side q px : Nat} (hc : Cons m) (hw : WF p)
    (h : openPos m p prm side q px = some (m', p', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum + p.C = m.Csum + p'.C ∧
    m'.oiL + longQ p = m.oiL + longQ p' ∧ m'.oiS + shortQ p = m.oiS + shortQ p' ∧ WF p' := by
  unfold openPos at h; unfold Cons WF longQ shortQ at *
  split at h
  · rename_i hg
    obtain ⟨hs0, hside, hq, hpx, hfee, hcs, hcap⟩ := hg
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hq0 : p.q = 0 := hw hs0
    rcases hside with rfl | rfl <;> simp [oiAdd, hs0, hq0] <;> omega
  · simp at h

/-- An opened position always posts initial margin, and the side's open interest
    stays within the cap backed by the house pool. -/
theorem openPos_margin {side q px : Nat} (h : openPos m p prm side q px = some (m', p', f)) :
    bpsOf q prm.imBps ≤ p'.C ∧ oiSide m' p' * 10000 ≤ m'.H * prm.oiCapBps ∧ p'.entry = px ∧ 0 < px := by
  unfold openPos at h
  split at h
  · rename_i hg
    obtain ⟨_, hside, _, hpx, hfee, _, hcap⟩ := hg
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    rcases hside with rfl | rfl <;> simp [oiSide, oiOf, oiAdd] at * <;> refine ⟨by omega, by omega, hpx⟩
  · simp at h

theorem settleCore_safe {gain loss : Nat} (hc : Cons m) (hcs : p.C ≤ m.Csum) (hoi : p.q ≤ oiSide m p) :
    Cons (settleCore m p gain loss).1 ∧ (settleCore m p gain loss).1.V = m.V ∧
    (settleCore m p gain loss).1.Csum + p.C = m.Csum + (settleCore m p gain loss).2.C ∧
    (settleCore m p gain loss).1.oiL + longQ p = m.oiL + longQ (settleCore m p gain loss).2 ∧
    (settleCore m p gain loss).1.oiS + shortQ p = m.oiS + shortQ (settleCore m p gain loss).2 ∧
    WF (settleCore m p gain loss).2 ∧ (settleCore m p gain loss).2.side = 0 := by
  unfold settleCore oiDrop Cons WF longQ shortQ at *
  unfold oiSide at hoi
  by_cases hs : p.side = 1 <;> simp [hs] at hoi ⊢ <;> omega

/-- A winner is paid at most what the house pool holds (plus the loss it just collected,
    which is zero for a winning position): `C' ≤ C + H`. -/
theorem settle_payout_le_pool {gain loss : Nat} :
    (settleCore m p gain loss).2.C ≤ p.C + m.H := by
  unfold settleCore; simp; omega

theorem closePos_safe {gain loss : Nat} (hc : Cons m)
    (h : closePos m p gain loss = some (m', p', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum + p.C = m.Csum + p'.C ∧
    m'.oiL + longQ p = m.oiL + longQ p' ∧ m'.oiS + shortQ p = m.oiS + shortQ p' ∧ WF p' := by
  unfold closePos at h
  split at h
  · rename_i hg
    obtain ⟨_, hcs, hoi⟩ := hg
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨a, b, c, d, e, g, _⟩ := settleCore_safe (gain := gain) (loss := loss) hc hcs hoi
    exact ⟨a, by simp [b], c, d, e, g⟩
  · simp at h

theorem liquidate_safe {gain loss : Nat} (hc : Cons m)
    (h : liquidate m p prm gain loss = some (m', p', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum + p.C = m.Csum + p'.C ∧
    m'.oiL + longQ p = m.oiL + longQ p' ∧ m'.oiS + shortQ p = m.oiS + shortQ p' ∧ WF p' := by
  unfold liquidate at h
  split at h
  · rename_i hg
    obtain ⟨_, hcs, hoi, _⟩ := hg
    obtain ⟨a, b, c, d, e, g, s0⟩ := settleCore_safe (gain := gain) (loss := loss) hc hcs hoi
    dsimp only at h
    split at h
    · rename_i hrw
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 := bpsOf_half_le (min (bpsOf p.q prm.liqBps) (settleCore m p gain loss).2.C)
      have h2 := Nat.min_le_right (bpsOf p.q prm.liqBps) (settleCore m p gain loss).2.C
      unfold Cons WF longQ shortQ at *
      simp [s0] at d e g ⊢
      refine ⟨?_, ?_, ?_, d, e, g⟩ <;> omega
    · simp at h
  · simp at h

/-- Only a position below maintenance margin (counting its gains) can be liquidated,
    and the liquidator is paid at most half the maximum penalty. -/
theorem liquidate_only_unhealthy {gain loss : Nat}
    (h : liquidate m p prm gain loss = some (m', p', f)) :
    p.C + gain < loss + bpsOf p.q prm.mmBps ∧ 2 * f.outAmt ≤ bpsOf p.q prm.liqBps ∧ f.inAmt = 0 := by
  unfold liquidate at h
  split at h
  · rename_i hg
    dsimp only at h
    split at h
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨hg.2.2.2, ?_, rfl⟩
      simp [bpsOf]
      have := Nat.min_le_left (p.q * prm.liqBps / 10000) (settleCore m p gain loss).2.C
      omega
    · simp at h
  · simp at h

theorem houseDeposit_safe {amt : Nat} (hc : Cons m) (h : houseDeposit m amt = some (m', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum = m.Csum ∧ m'.oiL = m.oiL ∧ m'.oiS = m.oiS := by
  unfold houseDeposit at h; unfold Cons at *
  split at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
  · simp at h

theorem houseWithdraw_safe {amt : Nat} (hc : Cons m) (h : houseWithdraw m prm amt = some (m', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum = m.Csum ∧ m'.oiL = m.oiL ∧ m'.oiS = m.oiS ∧
    m'.oiL * 10000 ≤ m'.H * prm.oiCapBps ∧ m'.oiS * 10000 ≤ m'.H * prm.oiCapBps := by
  unfold houseWithdraw at h; unfold Cons at *
  split at h
  · rename_i hg; simp at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
  · simp at h

theorem takeFees_safe {amt : Nat} (hc : Cons m) (h : takeFees m amt = some (m', f)) :
    Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum = m.Csum ∧ m'.oiL = m.oiL ∧ m'.oiS = m.oiS := by
  unfold takeFees at h; unfold Cons at *
  split at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
  · simp at h

end local_ops

/-! ## pnl rounds against the trader -/

/-- The gain is never more than the exact `q·|Δp|/entry`, the loss never less. -/
theorem pnl_rounds_against_trader (p : Pos) (price : Nat) (he : 0 < p.entry) :
    (pnl p price).1 * p.entry ≤ p.q * (if p.side = 1 then price - p.entry else p.entry - price) ∧
    p.q * (if p.side = 1 then p.entry - price else price - p.entry) ≤ (pnl p price).2 * p.entry := by
  unfold pnl
  have hne : p.entry ≠ 0 := by omega
  simp only [hne, ite_false]
  split
  · rename_i hcase
    refine ⟨Nat.div_mul_le_self _ _, ?_⟩
    have hz : (if p.side = 1 then p.entry - price else price - p.entry) = 0 := by
      by_cases hs : p.side = 1 <;> simp [hs] at hcase ⊢ <;> omega
    rw [hz]; simp
  · refine ⟨by simp, ?_⟩
    have key : ∀ a b : Nat, 0 < b → a ≤ (a + b - 1) / b * b := by
      intro a b hb
      have h1 := Nat.div_add_mod (a + b - 1) b
      have h2 := Nat.mod_lt (a + b - 1) hb
      rw [Nat.mul_comm] at h1
      omega
    exact key _ _ he

/-! ## The whole market: every reachable state is safe -/

def sumC : List Pos → Nat
  | [] => 0
  | p :: l => p.C + sumC l

def sumL : List Pos → Nat
  | [] => 0
  | p :: l => longQ p + sumL l

def sumS : List Pos → Nat
  | [] => 0
  | p :: l => shortQ p + sumS l

/-- A market and every position account that belongs to it. -/
structure Ex where
  m  : Mkt
  ps : List Pos

def Good (s : Ex) : Prop :=
  Cons s.m ∧ s.m.Csum = sumC s.ps ∧ s.m.oiL = sumL s.ps ∧ s.m.oiS = sumS s.ps ∧ ∀ p ∈ s.ps, WF p

inductive Op where
  | openAccount
  | deposit (j amt : Nat)
  | withdraw (j amt loss : Nat)
  | openPos (j side q px : Nat)
  | closePos (j gain loss : Nat)
  | liquidate (j gain loss : Nat)
  | houseDeposit (amt : Nat)
  | houseWithdraw (amt : Nat)
  | takeFees (amt : Nat)

/-- Apply a position operation to position `j`. -/
def onPos (s : Ex) (j : Nat) (k : Mkt → Pos → Option (Mkt × Pos × Flow)) : Option (Ex × Flow) :=
  match s.ps[j]? with
  | none => none
  | some p =>
    match k s.m p with
    | none => none
    | some (m', p', f) => some (⟨m', s.ps.set j p'⟩, f)

def onMkt (s : Ex) (r : Option (Mkt × Flow)) : Option (Ex × Flow) :=
  match r with
  | none => none
  | some (m', f) => some (⟨m', s.ps⟩, f)

def step (prm : Params) (s : Ex) : Op → Option (Ex × Flow)
  | .openAccount => some (⟨s.m, s.ps ++ [⟨0, 0, 0, 0⟩]⟩, ⟨0, 0⟩)
  | .deposit j amt => onPos s j (fun m p => deposit m p amt)
  | .withdraw j amt loss => onPos s j (fun m p => withdraw m p prm amt loss)
  | .openPos j side q px => onPos s j (fun m p => openPos m p prm side q px)
  | .closePos j gain loss => onPos s j (fun m p => closePos m p gain loss)
  | .liquidate j gain loss => onPos s j (fun m p => liquidate m p prm gain loss)
  | .houseDeposit amt => onMkt s (houseDeposit s.m amt)
  | .houseWithdraw amt => onMkt s (houseWithdraw s.m prm amt)
  | .takeFees amt => onMkt s (takeFees s.m amt)

/-- States reachable from an empty market, with total lamports paid in and out. -/
inductive Reachable (prm : Params) : Ex → Nat → Nat → Prop where
  | init : Reachable prm ⟨⟨0, 0, 0, 0, 0, 0⟩, []⟩ 0 0
  | step {s s' : Ex} {o : Op} {f : Flow} {i out : Nat} :
      Reachable prm s i out → step prm s o = some (s', f) →
      Reachable prm s' (i + f.inAmt) (out + f.outAmt)

/-! ### List bookkeeping -/

theorem sum_set {g : Pos → Nat} {S : List Pos → Nat}
    (hS0 : S [] = 0) (hS : ∀ p l, S (p :: l) = g p + S l) :
    ∀ (l : List Pos) (j : Nat) (p p' : Pos), l[j]? = some p → S (l.set j p') + g p = S l + g p'
  | [], _, _, _, h => by simp at h
  | a :: l, 0, p, p', h => by
      simp at h; subst h; simp [hS]; omega
  | a :: l, j + 1, p, p', h => by
      simp at h
      have ih := sum_set hS0 hS l j p p' h
      simp [hS]; omega

theorem sum_append {g : Pos → Nat} {S : List Pos → Nat}
    (hS0 : S [] = 0) (hS : ∀ p l, S (p :: l) = g p + S l) :
    ∀ (l : List Pos) (p : Pos), S (l ++ [p]) = S l + g p
  | [], p => by simp [hS, hS0]
  | a :: l, p => by
      have ih := sum_append hS0 hS l p
      simp [hS, ih]; omega

theorem sumC_set (l : List Pos) (j : Nat) (p p' : Pos) (h : l[j]? = some p) :
    sumC (l.set j p') + p.C = sumC l + p'.C :=
  sum_set (g := Pos.C) (S := sumC) rfl (fun _ _ => rfl) l j p p' h

theorem sumL_set (l : List Pos) (j : Nat) (p p' : Pos) (h : l[j]? = some p) :
    sumL (l.set j p') + longQ p = sumL l + longQ p' :=
  sum_set (g := longQ) (S := sumL) rfl (fun _ _ => rfl) l j p p' h

theorem sumS_set (l : List Pos) (j : Nat) (p p' : Pos) (h : l[j]? = some p) :
    sumS (l.set j p') + shortQ p = sumS l + shortQ p' :=
  sum_set (g := shortQ) (S := sumS) rfl (fun _ _ => rfl) l j p p' h

theorem sumC_le {l : List Pos} {p : Pos} (h : p ∈ l) : p.C ≤ sumC l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp at h; rcases h with rfl | h
    · simp [sumC]
    · have := ih h; simp [sumC]; omega

theorem wf_set {l : List Pos} {j : Nat} {p' : Pos} (hl : ∀ p ∈ l, WF p) (hp' : WF p') :
    ∀ p ∈ l.set j p', WF p := by
  intro p hp
  rcases List.mem_or_eq_of_mem_set hp with h | h
  · exact hl p h
  · subst h; exact hp'

/-- The position-level facts every position operation provides. -/
def PosStep (m m' : Mkt) (p p' : Pos) (f : Flow) : Prop :=
  Cons m' ∧ m'.V + f.outAmt = m.V + f.inAmt ∧ m'.Csum + p.C = m.Csum + p'.C ∧
  m'.oiL + longQ p = m.oiL + longQ p' ∧ m'.oiS + shortQ p = m.oiS + shortQ p' ∧ WF p'

theorem onPos_good {s s' : Ex} {j : Nat} {f : Flow} {k : Mkt → Pos → Option (Mkt × Pos × Flow)}
    (hg : Good s)
    (hk : ∀ p m' p' f, p ∈ s.ps → k s.m p = some (m', p', f) → PosStep s.m m' p p' f)
    (h : onPos s j k = some (s', f)) :
    Good s' ∧ s'.m.V + f.outAmt = s.m.V + f.inAmt := by
  unfold onPos at h
  split at h
  · simp at h
  · rename_i p hp
    split at h
    · simp at h
    · rename_i m' p' f' hk'
      simp at h; obtain ⟨rfl, rfl⟩ := h
      have hmem : p ∈ s.ps := List.mem_of_getElem? hp
      obtain ⟨a, b, c, d, e, w⟩ := hk p m' p' f' hmem hk'
      obtain ⟨_, gC, gL, gS, gW⟩ := hg
      have sc := sumC_set s.ps j p p' hp
      have sl := sumL_set s.ps j p p' hp
      have ss := sumS_set s.ps j p p' hp
      refine ⟨⟨a, ?_, ?_, ?_, wf_set gW w⟩, b⟩ <;> simp <;> omega

theorem step_good (prm : Params) {s s' : Ex} {o : Op} {f : Flow} (hg : Good s)
    (h : step prm s o = some (s', f)) : Good s' ∧ s'.m.V + f.outAmt = s.m.V + f.inAmt := by
  have hc : Cons s.m := hg.1
  have hle : ∀ p ∈ s.ps, p.C ≤ s.m.Csum := fun p hp => hg.2.1 ▸ sumC_le hp
  cases o with
  | openAccount =>
    simp [step] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a, gC, gL, gS, gW⟩ := hg
    refine ⟨⟨a, ?_, ?_, ?_, ?_⟩, by simp⟩
    · simp [gC, sum_append (g := Pos.C) (S := sumC) rfl (fun _ _ => rfl)]
    · simp [gL, sum_append (g := longQ) (S := sumL) rfl (fun _ _ => rfl), longQ]
    · simp [gS, sum_append (g := shortQ) (S := sumS) rfl (fun _ _ => rfl), shortQ]
    · intro p hp; simp at hp; rcases hp with hp | rfl
      · exact gW p hp
      · simp [WF]
  | deposit j amt =>
    simp only [step] at h
    refine onPos_good hg (fun p m' p' f _ hk => ?_) h
    obtain ⟨a, b, c, d, e, g, i, _⟩ := deposit_safe hc hk
    refine ⟨a, b, c, ?_, ?_, ?_⟩
    · simp [longQ, d, g, i]
    · simp [shortQ, e, g, i]
    · have := hg.2.2.2.2 p ‹_›; unfold WF at *; rw [g, i]; exact this
  | withdraw j amt loss =>
    simp only [step] at h
    refine onPos_good hg (fun p m' p' f _ hk => ?_) h
    obtain ⟨a, b, c, d, e, g, i, _⟩ := withdraw_safe hc hk
    refine ⟨a, b, c, ?_, ?_, ?_⟩
    · simp [longQ, d, g, i]
    · simp [shortQ, e, g, i]
    · have := hg.2.2.2.2 p ‹_›; unfold WF at *; rw [g, i]; exact this
  | openPos j side q px =>
    simp only [step] at h
    exact onPos_good hg (fun p m' p' f hp hk => openPos_safe hc (hg.2.2.2.2 p hp) hk) h
  | closePos j gain loss =>
    simp only [step] at h
    exact onPos_good hg (fun p m' p' f _ hk => closePos_safe hc hk) h
  | liquidate j gain loss =>
    simp only [step] at h
    exact onPos_good hg (fun p m' p' f _ hk => liquidate_safe hc hk) h
  | houseDeposit amt =>
    simp only [step, onMkt] at h
    split at h
    · simp at h
    · rename_i m' f' hk; simp at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a, b, c, d, e⟩ := houseDeposit_safe hc hk
      obtain ⟨_, gC, gL, gS, gW⟩ := hg
      exact ⟨⟨a, c ▸ gC, d ▸ gL, e ▸ gS, gW⟩, b⟩
  | houseWithdraw amt =>
    simp only [step, onMkt] at h
    split at h
    · simp at h
    · rename_i m' f' hk; simp at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a, b, c, d, e, _⟩ := houseWithdraw_safe hc hk
      obtain ⟨_, gC, gL, gS, gW⟩ := hg
      exact ⟨⟨a, c ▸ gC, d ▸ gL, e ▸ gS, gW⟩, b⟩
  | takeFees amt =>
    simp only [step, onMkt] at h
    split at h
    · simp at h
    · rename_i m' f' hk; simp at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a, b, c, d, e⟩ := takeFees_safe hc hk
      obtain ⟨_, gC, gL, gS, gW⟩ := hg
      exact ⟨⟨a, c ▸ gC, d ▸ gL, e ▸ gS, gW⟩, b⟩

/-- **Main theorem.** Every state reachable through any sequence of accepted operations,
    with any gains, losses, prices, sizes and amounts, is safe:
    * the vault holds exactly collateral + house pool + fees,
    * the market's collateral total equals the sum over every position account,
    * each side's open interest equals the sum of that side's positions,
    * and the vault equals everything paid in minus everything paid out. -/
theorem reachable_safe (prm : Params) {s : Ex} {i out : Nat} (h : Reachable prm s i out) :
    Good s ∧ s.m.V + out = i := by
  induction h with
  | init => exact ⟨⟨rfl, rfl, rfl, rfl, by simp⟩, rfl⟩
  | step _ hs ih =>
    obtain ⟨g', v'⟩ := step_good prm ih.1 hs
    exact ⟨g', by omega⟩

/-- Corollary: no position can ever hold more collateral than the vault. -/
theorem reachable_position_backed (prm : Params) {s : Ex} {i out : Nat} (h : Reachable prm s i out)
    {p : Pos} (hp : p ∈ s.ps) : p.C ≤ s.m.V := by
  obtain ⟨⟨hc, hC, _⟩, _⟩ := reachable_safe prm h
  have := sumC_le hp; unfold Cons at hc; omega

end Kernel
