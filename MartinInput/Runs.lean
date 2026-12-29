-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Weights

/-! # A cofinal sequence of trials and its finite compositions -/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Rows

structure Trials (I : Type) [LinearOrder I] where
  c : ℕ → I
  P : ∀ n, Probe (c n)
  fits : ∀ n, (P n).Fits (c (n+1))
  covers : ∀ i, ∃ n, i < c n

namespace Trials
variable {I : Type} [LinearOrder I] (A : Trials I)

def Accurate (g : Mat I → Tape) := ∀ n, (A.P n).Accurate g n

theorem increasing : StrictMono A.c := strictMono_nat_of_lt_succ fun n => (A.fits n).1

variable [Countable I]

theorem exists_good [Nonempty I] [NoMaxOrder I] {g : Mat I → Tape}
    (hg : Measurable g) (hd : Diffuse g) : ∃ A : Trials I, A.Accurate g := by
  obtain ⟨e,he⟩ := exists_surjective_nat I
  choose Q hQ using fun n i => probe_exists hg hd i n
  choose next hn hp using fun n i => (Q n i).fits_large (e n)
  let c := Nat.rec (motive := fun _ => I) (e 0) (fun n i => next n i)
  have hc : ∀ i, ∃ n, i < c n := by
    intro i
    obtain ⟨n,rfl⟩ := he i
    exact ⟨n+2,lt_of_le_of_lt (hn n (c n)) (hp (n+1) (c (n+1))).1⟩
  exact ⟨⟨c,fun n => Q n (c n),fun n => hp n (c n),hc⟩,fun n => hQ n (c n)⟩

def step (n : ℕ) (b : Bool) :=
  (A.P n).warp (A.fits n) n b

def D (r : Tape) : ℕ → Mat I → ℝ
  | 0 => fun _ => 1
  | n+1 => fun m => D r n m * (A.P n).d n (r n) m

def stages (r : Tape) : (n : ℕ) → Warp (A.c 0) (A.c n) (A.D r n)
  | 0 => Warp.trivial le_rfl
  | n+1 => (stages r n).chain (A.step n (r n)) (fun _ => rfl)

def run (r n) := (A.stages r n).T

@[simp] theorem run_zero (r z) : A.run r 0 z = z := rfl

theorem run_succ (r n z) :
    A.run r (n+1) z = (A.step n (r n)).T (A.run r n z) := rfl

theorem run_meas (n) : Measurable (fun q : Tape × Mat I => A.run q.1 n q.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have hb : IsLocallyConstant (fun q : Tape × Mat I => q.1 n) :=
      fun _ => (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_fst)
    exact lc_meas (f := fun b : Bool => fun q : Tape × Mat I =>
      (A.step n b).T (A.run q.1 n q.2)) hb (fun b => (A.step n b).meas.comp ih)

theorem run_signs {n} {r s : Tape} (h : s ∈ Cyl.cell n r) (z : Mat I) :
    A.run s n z = A.run r n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,run_succ,h n (by omega),ih (fun i hi => h i (by omega))]

theorem run_fix (r n z) : splice (A.c n) (A.run r n z) z = A.run r n z :=
  (A.stages r n).splice_of ((A.stages r n).hit z)

theorem run_pre {n k} (h : n ≤ k) (r z) :
    pre (A.c n) (A.run r k z) = pre (A.c n) (A.run r n z) := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have hx := (A.step k (r k)).earlier ((A.step k (r k)).hit (A.run r k z))
    exact (pre_sub (A.increasing.monotone h) hx).trans ih

theorem run_fresh (r n z w) :
    A.run r n (splice (A.c n) z w) = splice (A.c n) (A.run r n z) w := by
  have ha := (A.stages r n).adapted (pre_splice (A.c n) z w)
  have hf := A.run_fix r n (splice (A.c n) z w)
  have hh : pre (A.c n) (A.run r n (splice (A.c n) z w)) = pre (A.c n) (A.run r n z) := ha
  apply ext
  intro j
  rcases lt_or_ge j (A.c n) with h|h
  · rw [row_splice,if_pos h]
    exact pre_eq.mp hh j h
  · rw [← hf,row_splice,row_splice,row_splice,if_neg h.not_gt,if_neg h.not_gt,if_neg h.not_gt]

theorem D_pos (r n m) : 0 < A.D r n m := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos ih ((A.P n).d_pos n (r n) m)

omit [Countable I] in
theorem D_signs {n} {r s : Tape} (h : s ∈ Cyl.cell n r) (m : Mat I) :
    A.D s n m = A.D r n m := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [D,h n (by omega),ih (fun i hi => h i (by omega))]

omit [Countable I] in
theorem D_lc (n) : IsLocallyConstant (fun q : Tape × Mat I => A.D q.1 n q.2) := by
  induction n with
  | zero => exact IsLocallyConstant.const 1
  | succ n ih =>
    have hb : IsLocallyConstant (fun q : Tape × Mat I => q.1 n) :=
      fun _ => (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_fst)
    exact ih.mul (lc_family (f := fun b : Bool => fun q : Tape × Mat I =>
      (A.P n).d n b q.2) hb (fun b => ((A.P n).d_lc n b).comp_continuous continuous_snd))

#print axioms run_fresh
end Trials
end Rows

end Martin
end
