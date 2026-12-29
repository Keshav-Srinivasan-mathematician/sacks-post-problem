-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Presentation

/-! # Weak continuity against a measurable score

Extend the clopen tests to measurable sets by uniform approximation in
measure, then integrate the level sets of a bounded score.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

set_option linter.unusedSectionVars false
namespace Estimates
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

open Cuts

theorem Score.testFn {e : X → ℝ} (h : Score e) : TestFn e :=
  ⟨h.meas,1,fun x => (Real.norm_eq_abs _).symm.le.trans (h.norm x)⟩

theorem Score.set_error {e : X → ℝ} (h : Score e) {U V : Set X}
    (hu : MeasurableSet U) (hv : MeasurableSet V) :
    (∫ x in U, e x ∂μ) ≤ (∫ x in V, e x ∂μ) + μ.real (symmDiff U V) := by
  have hD := hu.diff hv
  have he := (h.int μ)
  have hsub : U ⊆ V ∪ (U \ V) := fun x hx => (em (x ∈ V)).imp_right (fun hv => ⟨hx,hv⟩)
  refine (setIntegral_mono_set (t := V ∪ (U \ V)) he.integrableOn (Eventually.of_forall h.pos)
    (Eventually.of_forall hsub)).trans ?_
  rw [setIntegral_union disjoint_sdiff_right hD he.integrableOn he.integrableOn]
  refine add_le_add le_rfl ?_
  refine (integral_mono (h.int _) (integrable_const (1:ℝ)) h.bound).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact measureReal_mono (fun _ hx => mem_symmDiff.mpr (.inl hx))

theorem Score.layer {e g : X → ℝ} (he : Score e) (hg : Score g) :
    (∫ x, g x * e x ∂μ) =
      ∫ r, ∫ x in {x | cut coin r ≤ g x}, e x ∂μ ∂coin := by
  let A := {q : Tape × X | cut coin q.1 ≤ g q.2}
  have ha : MeasurableSet A :=
    measurableSet_le ((cut_ct coin).measurable.comp measurable_fst) (hg.meas.comp measurable_snd)
  let G := A.indicator (fun q : Tape × X => e q.2)
  have hi : Integrable G (coin.prod μ) := (he.testFn.comp measurable_snd).int.indicator ha
  calc
    _ = ∫ x, ∫ r, G (r,x) ∂coin ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      have hx := ((cut_ct coin).measurable (measurableSet_Iic (a := g x)))
      change g x * e x = ∫ r, ((cut coin ⁻¹' Iic (g x)).indicator (fun _ => e x)) r ∂coin
      rw [integral_indicator_const _ hx,smul_eq_mul,(distribution coin ⟨hg.pos x,hg.bound x⟩).1]
    _ = ∫ r, ∫ x, G (r,x) ∂μ ∂coin :=
      (integral_prod_symm G hi).symm.trans (integral_prod G hi)
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro r
      exact integral_indicator (measurableSet_le (measurable_const (a := cut coin r)) hg.meas)

namespace Forecast
variable (F : Forecast μ)

theorem weak_set (n) {U : Set X} (hu : MeasurableSet U) :
    Continuous fun w => ∫ m in U, F.e w n m ∂μ := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨V,hv,hδ⟩ := clopen_error (μ := μ) hu (show 0 < ε/3 by linarith)
  have hv' := hv.isOpen.measurableSet
  have h := fun w => (F.score w n).set_error (μ := μ) hu hv'
  have h' := fun w => (F.score w n).set_error (μ := μ) hv' hu
  have ht : Tendsto (fun w => ∫ m in V, F.e w n m ∂μ) (𝓝 p)
      (𝓝 (∫ m in V, F.e p n m ∂μ)) := (F.weak n ⟨V,hv⟩).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by linarith)] with w hw
  rw [Real.dist_eq,abs_lt] at hw ⊢
  rw [symmDiff_comm V U] at h'
  constructor <;> linarith [h w,h p,h' w,h' p]

theorem weak_pair {g : X → ℝ} (hg : Score g) (n) :
    Continuous fun w => ∫ x, g x * F.e w n x ∂μ := by
  simp_rw [fun w => (F.score w n).layer (μ := μ) hg]
  let U := fun r => {x | cut coin r ≤ g x}
  have hU : ∀ r, MeasurableSet (U r) := fun _ => measurableSet_le measurable_const hg.meas
  have hI : ∀ w, Integrable (fun r => ∫ x in U r, F.e w n x ∂μ) coin := by
    intro w
    let A := {q : Tape × X | cut coin q.1 ≤ g q.2}
    have ha : MeasurableSet A :=
      measurableSet_le ((cut_ct coin).measurable.comp measurable_fst) (hg.meas.comp measurable_snd)
    let G := A.indicator (fun q : Tape × X => F.e w n q.2)
    have hi : Integrable G (coin.prod μ) :=
      ((F.score w n).testFn.comp measurable_snd).int.indicator ha
    exact hi.integral_prod_left.congr (Eventually.of_forall fun r => integral_indicator (hU r))
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_integral_filter_of_dominated_convergence (fun r => 1)
    (Eventually.of_forall fun w => (hI w).aestronglyMeasurable) _ (integrable_const _)
  · exact Eventually.of_forall fun r => (F.weak_set n (hU r)).continuousAt
  · apply Eventually.of_forall
    intro w
    apply Eventually.of_forall
    intro r
    obtain ⟨h,h'⟩ := (F.score w n).set_mem μ (U r)
    rw [Real.norm_of_nonneg h]
    exact h'

#print axioms weak_pair
end Forecast
end Estimates

end Martin
end
