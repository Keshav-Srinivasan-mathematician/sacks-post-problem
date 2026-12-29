-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Control

/-! # Two sign sequences on the same matrix

Both observations have fair marginal law. The second test uses the
first past's choice, and is unchanged by flipping the current first
sign. The first test, by contrast, has a predictable signed bias.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Rows
abbrev Sample (I : Type) := (Tape × Tape) × Mat I
abbrev joint (I : Type) := twins.prod (law I)

variable {I : Type}
def turn (n : ℕ) (q : Sample I) : Sample I := ((Cyl.flip n q.1.1,q.1.2),q.2)
def spin (n : ℕ) (q : Sample I) := sgn (q.1.1 n)

theorem turn_pmp (n) : MeasurePreserving (turn (I := I) n) (joint I) (joint I) :=
  ((pmp_plus (RandomJoin.singleton n)).prod (MeasurePreserving.id coin)).prod
    (MeasurePreserving.id _)

@[simp] theorem spin_turn (n) (q : Sample I) : spin n (turn n q) = -spin n q := by
  simp only [spin,turn,flip_here,sgn_neg]

theorem spin_test (n) : TestFn (spin (I := I) n) :=
  ⟨(measurable_of_finite sgn).comp ((measurable_pi_apply n).comp measurable_fst.fst),
    1,fun _ => (abs_sgn _).le⟩

theorem spin_zero {n} {g : Sample I → ℝ} (hg : TestFn g)
    (he : ∀ q, g (turn n q) = g q) :
    (∫ q, spin n q * g q ∂joint I) = 0 := by
  have hh := ((spin_test n).mul hg).avg (turn_pmp n)
  simp only [spin_turn,he,neg_mul,integral_neg] at hh
  linarith

theorem bit_test {X : Type} [MeasurableSpace X] {S : Set X} (hs : MeasurableSet S) :
    TestFn (fun x => bitVal (x ∈ S)) := by
  have he : (fun x => bitVal (x ∈ S)) = S.indicator 1 :=
    funext fun x => by by_cases h : x ∈ S <;> simp [h,bitVal]
  rw [he]
  exact TestFn.ind hs

variable [Countable I] [LinearOrder I]

theorem joint_mean {f g : Sample I → ℝ} (hf : TestFn f) (hg : TestFn g) {i : I}
    (he : ∀ r z, mean i (fun w => f (r,w)) z = mean i (fun w => g (r,w)) z) :
    (∫ q, f q ∂joint I) = ∫ q, g q ∂joint I := by
  rw [integral_prod _ hf.int,integral_prod _ hg.int]
  apply integral_congr_ae
  filter_upwards with r
  have ha : TestFn (fun w => f (r,w)) := hf.comp (measurable_const.prodMk measurable_id)
  have hb : TestFn (fun w => g (r,w)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [mean_int i ha,mean_int i hb]
  exact integral_congr_ae (Eventually.of_forall (he r))

namespace Trials
variable (A : Trials I)

def L (q : Sample I) := A.F q.1.1 q.2
def R (q : Sample I) := A.F q.1.2 q.2

theorem L_pmp : MeasurePreserving A.L (joint I) (law I) := by
  have h : MeasurePreserving Prod.fst twins coin := ⟨measurable_fst,by simp [twins]⟩
  exact A.F_pmp.comp (h.prod (MeasurePreserving.id _))

theorem R_pmp : MeasurePreserving A.R (joint I) (law I) := by
  have h : MeasurePreserving Prod.snd twins coin := ⟨measurable_snd,by simp [twins]⟩
  exact A.F_pmp.comp (h.prod (MeasurePreserving.id _))

def obs (n : ℕ) (q) := (A.P n).B (A.L q)
def other (n : ℕ) (q) := (A.P n).H (A.L q) (A.R q)
def prob (n : ℕ) (q) := (A.P n).p (A.L q)
def varp (n : ℕ) (q) := A.prob n q * (1 - A.prob n q)

theorem obs_test (n) : TestFn (A.obs n) :=
  (TestFn.lc (A.P n).B_lc).comp A.L_pmp.measurable

theorem other_test (n) : TestFn (A.other n) :=
  (TestFn.lc (A.P n).lc).comp (A.L_pmp.measurable.prodMk A.R_pmp.measurable)

theorem prob_test (n) : TestFn (A.prob n) :=
  (TestFn.lc (A.P n).p_lc).comp A.L_pmp.measurable

theorem varp_test (n) : TestFn (A.varp n) :=
  (A.prob_test n).mul ((TestFn.const 1).sub (A.prob_test n))

theorem varp_nonneg (n q) : 0 ≤ A.varp n q :=
  mul_nonneg ((A.P n).p_mem _).1 (sub_nonneg.mpr ((A.P n).p_mem _).2)

theorem varp_lb {n q} (h : A.prob n q ∈ Icc (1/4:ℝ) (3/4)) :
    3/16 ≤ A.varp n q := by
  unfold varp
  nlinarith [h.1,h.2]

theorem pre_F_turn (q : Sample I) (n) :
    pre (A.c n) (A.L (turn n q)) = pre (A.c n) (A.L q) := by
  simp only [turn,L,A.F_pre n,A.run_signs (Cyl.flip_mem n q.1.1)]

theorem prob_turn (n q) : A.prob n (turn n q) = A.prob n q :=
  (A.P n).p_past (A.pre_F_turn q n)

theorem other_turn (n q) : A.other n (turn n q) = A.other n q :=
  congrFun ((A.P n).past (A.pre_F_turn q n)) (A.R q)

theorem pre_F_fresh (r n z w) :
    pre (A.c n) (A.F r (splice (A.c n) z w)) = pre (A.c n) (A.F r z) := by
  rw [F_pre,F_pre,A.run_fresh,pre_splice]

theorem prob_fresh (r n z w) :
    A.prob n (r,splice (A.c n) z w) = A.prob n (r,z) :=
  (A.P n).p_past (A.pre_F_fresh r.1 n z w)

theorem trial_mean (r : Tape × Tape) (n : ℕ) (z) :
    mean (A.c n) (fun w => A.obs n (r,w)) z =
      A.prob n (r,z) + spin n (r,z) * δ n * A.varp n (r,z) := by
  let P := A.P n
  have ht : ∀ w, A.obs n (r,splice (A.c n) z w) =
      P.B ((A.step n (r.1 n)).T (splice (A.c n) (A.run r.1 n z) w)) := by
    intro w
    apply Eq.trans (P.B_past (A.fits n) (A.F_pre (n+1) r.1 (splice (A.c n) z w)))
    rw [A.run_succ,A.run_fresh]
  have hp : A.prob n (r,z) = P.p (A.run r.1 n z) := P.p_past (A.F_pre _ _ _)
  unfold varp
  rw [hp]
  simp only [mean,ht]
  exact P.moved_mean (A.fits n) n (r.1 n) (A.run r.1 n z)

#print axioms trial_mean
end Trials
end Rows

end Martin
end
