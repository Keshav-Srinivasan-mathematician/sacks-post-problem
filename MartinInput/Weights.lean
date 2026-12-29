-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Probe
import Mathlib.Analysis.PSeries

/-! # The likelihoods of successive trials

The perturbation size has divergent sum. Its square is small enough
that a telescoping bound on reciprocal likelihoods stays below two.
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

def sgn (b : Bool) : ℝ := if b then 1 else -1
def δ (n : ℕ) := 1 / ((n:ℝ)+4)

theorem sgn_neg (b) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]
theorem sgn_sq (b) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]
theorem abs_sgn (b) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

theorem δ_pos (n) : 0 < δ n := by unfold δ; positivity
theorem δ_le (n) : δ n ≤ 1/2 := by
  rw [δ,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem δ_diverges : ¬ Summable δ := by
  have h := mt (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)) 4).mp
    Real.not_summable_one_div_natCast
  unfold δ
  simpa using h

def cap (n : ℕ) := 2 * (1 - 2 * δ n)

theorem cap_zero : cap 0 = 1 := by norm_num [cap,δ]

theorem cap_le (n) : cap n ≤ 2 := by unfold cap; linarith [δ_pos n]

theorem cap_step (n) : cap n * (1 + 2 * δ n ^ 2) ≤ cap (n+1) := by
  unfold cap δ
  push_cast
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem inv_perturb {x : ℝ} (n : ℕ) (h : |x| ≤ δ n) :
    (1+x)⁻¹ ≤ 1 - x + 2 * δ n ^ 2 := by
  have hx : 1/2 ≤ 1+x := by linarith [(abs_le.mp h).1,δ_le n]
  have hy : x^2 ≤ δ n^2 := by nlinarith [sq_abs x,abs_nonneg x,δ_pos n]
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1+x)]
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (δ n))]

namespace Probe
variable {I : Type} [LinearOrder I] {i u : I} (P : Probe i)

def drift (n : ℕ) (b : Bool) (m) := sgn b * δ n * (P.B m - P.p m)
def d (n : ℕ) (b : Bool) (m) := 1 + P.drift n b m

theorem drift_lc (n b) : IsLocallyConstant (P.drift n b) :=
  (P.B_lc.sub P.p_lc).comp (fun t => sgn b * δ n * t)

theorem d_lc (n b) : IsLocallyConstant (P.d n b) :=
  (P.drift_lc n b).comp (fun t => 1 + t)

theorem d_past (n b) (h : P.Fits u) : Past u (P.d n b) := by
  intro m z he
  rw [d,d,drift,drift,P.B_past h he,P.p_past.mono h.1.le he]

theorem B_mem (m) : P.B m ∈ Icc (0:ℝ) 1 := by
  rcases (show P.B m = 0 ∨ P.B m = 1 from P.binary m m) with h|h <;> simp [h]

theorem B_sq (m) : P.B m * P.B m = P.B m := by
  rcases (show P.B m = 0 ∨ P.B m = 1 from P.binary m m) with h|h <;> simp [h]

variable [Countable I]

theorem p_mem (m) : P.p m ∈ Icc (0:ℝ) 1 := by
  have h := TestFn.lc P.B_lc
  have ha := mean_mono (TestFn.const 0) h (fun m => (P.B_mem m).1) i m
  have hb := mean_mono h (TestFn.const 1) (fun m => (P.B_mem m).2) i m
  rw [mean_const] at ha hb
  exact ⟨ha,hb⟩

theorem drift_le (n b m) : |P.drift n b m| ≤ δ n := by
  rw [drift,abs_mul,abs_mul,abs_sgn,one_mul,abs_of_pos (δ_pos _)]
  exact mul_le_of_le_one_right (δ_pos n).le (abs_le.mpr
    (by have h := P.p_mem m; have h' := P.B_mem m; constructor <;> linarith [h.1,h.2,h'.1,h'.2]))

theorem d_lb (n b m) : 1/2 ≤ P.d n b m := by
  rw [d]
  linarith [(abs_le.mp (P.drift_le n b m)).1,δ_le n]

theorem d_pos (n b m) : 0 < P.d n b m := lt_of_lt_of_le (by norm_num) (P.d_lb n b m)

theorem drift_mean (n b m) : mean i (P.drift n b) m = 0 := by
  unfold drift
  rw [mean_mul (f := fun _ => sgn b * δ n) (fun _ _ _ => rfl),
    mean_sub (TestFn.lc P.B_lc) (TestFn.lc P.p_lc),mean_eq P.p_past]
  simp [p]

theorem d_mean (n b m) : mean i (P.d n b) m = 1 := by
  unfold d
  rw [mean_add (TestFn.const 1) (TestFn.lc (P.drift_lc n b)),mean_const,
    P.drift_mean,add_zero]

theorem inverse_mean (n b m) : mean i (fun x => (P.d n b x)⁻¹) m ≤ 1 + 2 * δ n ^ 2 := by
  have h := TestFn.lc (P.drift_lc n b)
  have hc := TestFn.const (X := Mat I) (2 * δ n ^ 2)
  apply (mean_mono (TestFn.lc ((P.d_lc n b).comp fun a => a⁻¹))
    (((TestFn.const 1).sub h).add hc) (fun x => inv_perturb _ (P.drift_le n b x)) i m).trans
  rw [mean_add ((TestFn.const 1).sub h) hc,mean_sub (TestFn.const 1) h,
    mean_const,mean_const,P.drift_mean,sub_zero]

omit [Countable I] in
theorem biased_mean (n b m) :
    mean i (fun x => P.d n b x * P.B x) m =
      P.p m + sgn b * δ n * (P.p m * (1-P.p m)) := by
  let a := fun x => 1 + sgn b * δ n * (1-P.p x)
  have ha : Past i a := fun _ _ h => by simp only [a,P.p_past h]
  have he : (fun x => P.d n b x * P.B x) = fun x => a x * P.B x := by
    funext x
    unfold a d drift
    linear_combination sgn b * δ n * P.B_sq x
  rw [he,mean_mul ha]
  change a m * P.p m = _
  unfold a
  ring

def warp (h : P.Fits u) (n b) : Warp i u (P.d n b) :=
  Classical.choice (warp_exists h.1.le (P.d_lc _ _) (P.d_past _ _ h)
    (P.d_lb _ _) (P.d_mean _ _))

theorem moved_mean (h : P.Fits u) (n b m) :
    mean i (fun z => P.B ((P.warp h n b).T z)) m =
      P.p m + sgn b * δ n * (P.p m * (1-P.p m)) :=
  ((P.warp h n b).test le_rfl (TestFn.lc P.B_lc) m).trans (P.biased_mean n b m)

#print axioms inverse_mean
#print axioms moved_mean
end Probe
end Rows

end Martin
end
