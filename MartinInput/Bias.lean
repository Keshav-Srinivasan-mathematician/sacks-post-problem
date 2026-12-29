-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import PairTrials

/-! # A lower bound for disagreement

The past event can be arbitrary provided it is unchanged by a fresh
tail or by a flip of the current first sign. Integrating the signed
difference cancels the second observation and the constant term in
the first. The remaining term is the conditional variance.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Rows.Trials
variable {I : Type} [Countable I] [LinearOrder I] (A : Trials I)
    {n : ℕ} {S : Set (Sample I)}

structure Known (n : ℕ) (S : Set (Sample I)) : Prop where
  meas : MeasurableSet S
  flip : ∀ q, turn n q ∈ S ↔ q ∈ S
  fresh : ∀ r z w, (r,splice (A.c n) z w) ∈ S ↔ (r,z) ∈ S

def signal (n : ℕ) (S : Set (Sample I)) (q) :=
  spin n q * (bitVal (q ∈ S) * A.obs n q) - spin n q * (bitVal (q ∈ S) * A.other n q)

theorem signal_test (n) (hs : MeasurableSet S) : TestFn (A.signal n S) :=
  ((spin_test n).mul ((bit_test hs).mul (A.obs_test n))).sub
    ((spin_test n).mul ((bit_test hs).mul (A.other_test n)))

theorem signed_bias (h : A.Known n S) :
    (∫ q, A.signal n S q ∂joint I) =
      δ n * ∫ q, bitVal (q ∈ S) * A.varp n q ∂joint I := by
  let e := fun q => bitVal (q ∈ S)
  have he : TestFn e := bit_test h.meas
  have ho := (spin_test n).mul (he.mul (A.obs_test n))
  have hc := (spin_test n).mul (he.mul (A.other_test n))
  have hp := (spin_test n).mul (he.mul (A.prob_test n))
  have hv := (TestFn.const (δ n)).mul (he.mul (A.varp_test n))
  have h₁ : (∫ q, spin n q * (e q * A.other n q) ∂joint I) = 0 :=
    spin_zero (he.mul (A.other_test n)) (fun q => by simp only [e,h.flip,A.other_turn])
  have h₂ : (∫ q, spin n q * (e q * A.prob n q) ∂joint I) = 0 :=
    spin_zero (he.mul (A.prob_test n)) (fun q => by simp only [e,h.flip,A.prob_turn])
  have heq := joint_mean ho (hp.add hv) (i := A.c n) (by
    intro r z
    have h₃ : ∀ w, e (r,splice (A.c n) z w) = e (r,z) :=
      fun w => congrArg bitVal (propext (h.fresh r z w))
    have h₄ : ∀ w, spin n (r,splice (A.c n) z w) = spin n (r,z) := fun _ => rfl
    simp only [mean,h₃,h₄,varp,A.prob_fresh,integral_const_mul]
    rw [integral_const]
    have h₅ := A.trial_mean r n z
    unfold mean varp at h₅
    rw [h₅,show (law I).real univ = 1 by simp,one_smul]
    unfold spin
    linear_combination e (r,z) * δ n * (A.prob n (r,z) * (1-A.prob n (r,z))) *
      sgn_sq (r.1 n))
  rw [integral_add hp.int hv.int,integral_const_mul,h₂,zero_add] at heq
  unfold signal
  rw [integral_sub ho.int hc.int,h₁,sub_zero]
  exact heq

def agree (n : ℕ) := {q | A.obs n q = A.other n q}

theorem agree_meas (n) : MeasurableSet (A.agree n) :=
  measurableSet_eq_fun (A.obs_test n).meas (A.other_test n).meas

theorem signal_le (n) (S : Set (Sample I)) (q) :
    A.signal n S q ≤ bitVal (q ∈ S \ A.agree n) := by
  by_cases hs : q ∈ S
  · by_cases ha : q ∈ A.agree n
    · have he : A.obs n q = A.other n q := ha
      simp [signal,he,bitVal,hs,ha]
    · have ho : A.obs n q = 0 ∨ A.obs n q = 1 := (A.P n).binary _ _
      have hc : A.other n q = 0 ∨ A.other n q = 1 := (A.P n).binary _ _
      have ht : |spin n q| = 1 := abs_sgn _
      rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at ht
      rcases ho with ho|ho <;> rcases hc with hc|hc <;> rcases ht with ht|ht <;>
        norm_num [signal,hs,ha,ho,hc,ht,bitVal]
  · simp [signal,hs,bitVal]

theorem lose_mass (h : A.Known n S) {E : Set (Sample I)} (he : MeasurableSet E) (hs : E ⊆ S)
    (hp : ∀ q ∈ E, A.prob n q ∈ Icc (1/4:ℝ) (3/4)) :
    δ n * (3/16 * (joint I).real E) ≤ (joint I).real (S \ A.agree n) := by
  rw [mass_bit _ he,mass_bit _ (h.meas.diff (A.agree_meas n)),← integral_const_mul]
  apply le_trans _ (integral_mono (A.signal_test n h.meas).int
    (bit_test (h.meas.diff (A.agree_meas n))).int (A.signal_le n S))
  rw [A.signed_bias h]
  apply mul_le_mul_of_nonneg_left _ (δ_pos n).le
  apply integral_mono ((TestFn.const _).mul (bit_test he)).int
    ((bit_test h.meas).mul (A.varp_test n)).int
  intro q
  by_cases hx : q ∈ E
  · simpa only [bitVal,if_pos hx,if_pos (hs hx),one_mul,mul_one] using A.varp_lb (hp q hx)
  · by_cases hq : q ∈ S <;> simp [bitVal,hx,hq,A.varp_nonneg]

#print axioms lose_mass
end Rows.Trials

end Martin
end
