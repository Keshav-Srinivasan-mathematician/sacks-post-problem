-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Runs

/-! # Two estimates for finite compositions

At every raw matrix, averaging the likelihood over independent signs
gives one. At every sign sequence, averaging the reciprocal likelihood
over matrices gives at most two. Both bounds are uniform in the number
of trials.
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

@[simp] theorem flip_here (n r) : Cyl.flip n r n = !(r n) := by
  simp [Cyl.flip,plus,RandomJoin.singleton]

theorem flip_avg {f : Tape → ℝ} (hf : TestFn f) (n : ℕ) :
    (∫ r, f (Cyl.flip n r) ∂coin) = ∫ r, f r ∂coin :=
  hf.avg (pmp_plus (RandomJoin.singleton n))

theorem flip_zero {f : Tape → ℝ} (hf : TestFn f) {n}
    (he : ∀ r, f (Cyl.flip n r) = -f r) : (∫ r, f r ∂coin) = 0 := by
  have hh := flip_avg hf n
  simp_rw [he,integral_neg] at hh
  linarith

namespace Trials
variable {I : Type} [LinearOrder I] (A : Trials I)

variable [Countable I]

theorem D_avg (n : ℕ) (m) : (∫ r, A.D r n m ∂coin) = 1 := by
  induction n with
  | zero => change (∫ _ : Tape, (1:ℝ) ∂coin) = 1; simp
  | succ n ih =>
    have hf := (TestFn.lc (A.D_lc (n+1))).comp
      (measurable_id.prodMk (measurable_const (a := m)))
    have h := integral_add (μ := coin) hf.int
      (hf.comp (pmp_plus (RandomJoin.singleton n)).measurable).int
    change (∫ r, A.D r (n+1) m + A.D (Cyl.flip n r) (n+1) m ∂coin) =
      (∫ r, A.D r (n+1) m ∂coin) + ∫ r, A.D (Cyl.flip n r) (n+1) m ∂coin at h
    have he : ∀ r, A.D r (n+1) m + A.D (Cyl.flip n r) (n+1) m = 2 * A.D r n m := by
      intro r
      simp only [D,A.D_signs (Cyl.flip_mem n r),Probe.d,Probe.drift,flip_here,sgn_neg]
      ring
    have h' : TestFn (fun r => A.D r (n+1) m) := hf
    rw [flip_avg h' n] at h
    simp_rw [he,integral_const_mul,ih] at h
    linarith

theorem inverse_bound (r n) :
    (∫ m, (A.D r n m)⁻¹ ∂law I) ≤ cap n := by
  induction n with
  | zero =>
    change (∫ _ : Mat I, (1:ℝ)⁻¹ ∂law I) ≤ cap 0
    simp [cap_zero]
  | succ n ih =>
    let f := fun m => (A.D r n m)⁻¹
    let g := fun m => ((A.P n).d n (r n) m)⁻¹
    have hf : TestFn f := TestFn.lc ((A.stages r n).weight.comp (fun v => v⁻¹))
    have hg : TestFn g := TestFn.lc (((A.P n).d_lc n (r n)).comp (fun v => v⁻¹))
    have hp : Past (A.c n) f := fun _ _ h => congrArg Inv.inv ((A.stages r n).past h)
    have he : (fun m => (A.D r (n+1) m)⁻¹) = fun m => f m * g m :=
      funext fun m => by simp [D,f,g,mul_comm]
    let t := 1 + 2 * δ n ^ 2
    rw [he,mean_int (A.c n) (hf.mul hg)]
    have hm := mean_lc (A.c n) (f := fun m => f m * g m)
      (((A.stages r n).weight.comp (fun v => v⁻¹)).mul
        (((A.P n).d_lc n (r n)).comp (fun v => v⁻¹)))
    apply le_trans (integral_mono (TestFn.lc hm).int (hf.mul (TestFn.const t)).int ?_)
    · rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right ih (show 0 ≤ t by unfold t; positivity)).trans (cap_step n)
    · intro m
      rw [mean_mul hp]
      exact mul_le_mul_of_nonneg_left ((A.P n).inverse_mean n (r n) m)
        (inv_pos.mpr (A.D_pos r n m)).le

theorem run_avg {g : Mat I → ℝ} (hg : TestFn g) (n) :
    (∫ q : Tape × Mat I, g (A.run q.1 n q.2) ∂coin.prod (law I)) = ∫ m, g m ∂law I := by
  have hf := (TestFn.lc (A.D_lc n)).mul (hg.comp measurable_snd)
  rw [integral_prod _ (hg.comp (A.run_meas n)).int]
  calc
    _ = ∫ r, ∫ m, A.D r n m * g m ∂law I ∂coin :=
      integral_congr_ae (Eventually.of_forall fun r => (A.stages r n).total hg)
    _ = ∫ m, ∫ r, A.D r n m * g m ∂coin ∂law I :=
      integral_integral_swap (f := fun r m => A.D r n m * g m) hf.int
    _ = _ := by simp_rw [integral_mul_const,A.D_avg,one_mul]

#print axioms run_avg
#print axioms inverse_bound
end Trials
end Rows

end Martin
end
