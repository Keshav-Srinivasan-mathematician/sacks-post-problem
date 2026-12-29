import DncFiniteREA
open MeasureTheory Set TopologicalSpace
open Filter hiding join
open SacksChecks SacksChecks.Effective SacksChecks.Effective.Oracle
open Encodable
open scoped Computability Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace FourDNC

/-! Finite REA degrees and bounded-change approximations. -/

variable {x y z A : Tape} {n : ℕ}

theorem CEIn.up (h : CEIn x A) (hxy : degree x ≤ degree y) : CEIn y A := by
  obtain ⟨q,hq,he⟩ := h
  exact ⟨q,TuringReducible.trans hq hxy,he⟩

theorem search_ce {P : ℕ → Tape → Prop} (hp : Search P)
    (he : ∀ n, A n = true ↔ P n x) : CEIn x A := by
  let f := fun y : Tape => fun n => flag (P n y)
  have hf : CE f := hp.iff (fun _ _ => (flag_true _).symm)
  have e : A = f x := by
    funext j
    dsimp only [f]
    rw [← he]
    cases A j <;> simp
  rw [e]
  exact ce_in hf x

theorem tab_below {v : ℕ → Tape → Bool} (hv : Tab v) (x : Tape) :
    degree (fun i => v i x) ≤ degree x := by
  have h : Query fun a : Atom => fun z => v a.1 z = a.2 :=
    ((hv.pre Primrec.fst).pair (Tab.pure Primrec.snd)).query
      (r := fun d => d.1 = d.2) (by fun_prop)
  exact Oracle.le_iff.mpr (h.search.reduces (fun _ _ => Iff.rfl))

def Level (n : ℕ) (x z : Tape) :=
  ∃ us : Tower.Stack, us.length = n ∧ degree z = degree (Tower.tip us x)

theorem Level.zero (x : Tape) : Level 0 x x := ⟨[],rfl,rfl⟩

theorem Level.step (hz : Level n x z) (ha : CEIn z A) : Level (n+1) x (join z A) := by
  obtain ⟨us,hn,he⟩ := hz
  obtain ⟨u,hu⟩ := (ha.up he.le).list
  exact ⟨u::us,by simp [hn],join_eq he (congrArg degree hu.symm)⟩

theorem Level.congr (hz : Level n x z) (he : degree y = degree z) : Level n x y := by
  obtain ⟨us,hm,h⟩ := hz
  exact ⟨us,hm,he.trans h⟩

theorem Level.finite (hz : Level n x z) : FiniteREA x z := by
  obtain ⟨us,_,h⟩ := hz
  exact ⟨us,h⟩

theorem Level.base (hz : Level n x z) : degree x ≤ degree z := by
  obtain ⟨us,_,h⟩ := hz
  exact (Tower.base_le _ _).trans h.ge

/-- The raw tower presentation is equivalent to the usual inductive
degree presentation. -/
theorem level_step_iff :
    Level (n+1) x z ↔ ∃ y a, Level n x y ∧ CEIn y a ∧ degree z = degree (join y a) := by
  constructor
  · rintro ⟨us,hn,hz⟩
    cases us with
    | nil => simp at hn
    | cons u us =>
      have hu : CE u.answer :=
        ⟨_,⟨_,u.pr,fun _ _ => Iff.rfl⟩,fun _ _ => (flag_true _).symm⟩
      exact ⟨Tower.tip us x,u.answer (Tower.tip us x),⟨us,by simpa using hn,rfl⟩,ce_in hu _,hz⟩
  · rintro ⟨y,a,hy,ha,he⟩
    exact (hy.step ha).congr he

namespace Changes

/-- An alternating subsequence of k+1 values ending at stage s.
There are at most n changes iff no such witness exists for k=n+1. -/
def Flips (a : Tape) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | k+1, j, s => ∃ r < s, Flips a k j r ∧ a (Nat.pair j r) ≠ a (Nat.pair j s)

def Disagreement (a A : Tape) (k : ℕ) : Tape :=
  fun q => flag (Flips a k (Nat.unpair q).1 (Nat.unpair q).2 ∧ a q ≠ A (Nat.unpair q).1)

theorem disagreement_pair (a A : Tape) (k j s : ℕ) :
    Disagreement a A k (Nat.pair j s) = true ↔
      Flips a k j s ∧ a (Nat.pair j s) ≠ A j := by
  simp only [Disagreement,flag_true,Nat.unpair_pair]

theorem flips_query {B : Type} [Primcodable B] (k : ℕ) {j s : B → ℕ}
    (hj : Primrec j) (hs : Primrec s) : Query fun d a => Flips a k (j d) (s d) := by
  induction k generalizing B with
  | zero => exact Query.pure (Check.const True)
  | succ k ih =>
    have h₁ := Tab.read (ppair (hj.comp (@Primrec.fst B ℕ _ _)) Primrec.snd)
    have h₂ := Tab.read ((ppair hj hs).comp (@Primrec.fst B ℕ _ _))
    have hn := ((h₁.pair h₂).query (r := fun v => v.1 = v.2) (by fun_prop)).not
    exact Query.bEx hs ((ih (hj.comp Primrec.fst) Primrec.snd).and hn)

theorem disagree_le (a A : Tape) (k : ℕ) : degree (Disagreement a A k) ≤ degree (join a A) := by
  have h₁ := Tab.read (i := fun q : ℕ => 2*q) (by fun_prop)
  have h₂ := Tab.read (i := fun q : ℕ => 2*(Nat.unpair q).1+1) (by fun_prop)
  have h := (flips_query k (j := fun q => (Nat.unpair q).1)
    (s := fun q => (Nat.unpair q).2) (by fun_prop) (by fun_prop)).even.and
    ((h₁.pair h₂).query (r := fun v => v.1 = v.2) (by fun_prop)).not
  simpa only [Disagreement,evens_join,join_even,join_odd] using tab_below h.tab (join a A)

end Changes

/-- The approximation is coded on pairs of (input, stage). It starts
with zero, converges pointwise, and changes at most n times per input. -/
def NCE (n : ℕ) (x A : Tape) :=
  ∃ a : Tape, degree a ≤ degree x ∧ (∀ j, a (Nat.pair j 0) = false) ∧
    (∀ j, ∀ᶠ t in atTop, a (Nat.pair j t) = A j) ∧
    (∀ j s, ¬ Changes.Flips a (n+1) j s)

end FourDNC
end
