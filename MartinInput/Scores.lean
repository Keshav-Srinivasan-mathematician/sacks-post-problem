-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Contents
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Realization and order of clopen estimates -/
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

section
variable {X : Type} [MeasurableSpace X] {e : X → ℝ}

/-- A measurable unit interval valued prediction. -/
structure Score (e : X → ℝ) : Prop where
  meas : Measurable e
  pos : ∀ x, 0 ≤ e x
  bound : ∀ x, e x ≤ 1

theorem Score.norm (h : Score e) (x : X) : ‖e x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (h.pos x)]
  exact h.bound x

theorem Score.int (h : Score e) (μ : Measure X) [IsFiniteMeasure μ] : Integrable e μ :=
  (integrable_const (1:ℝ)).mono' h.meas.aestronglyMeasurable (Eventually.of_forall h.norm)

theorem Score.compl (h : Score e) : Score (fun x => 1 - e x) :=
  ⟨measurable_const.sub h.meas,fun x => sub_nonneg.mpr (h.bound x),
    fun x => sub_le_self _ (h.pos x)⟩

variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem Score.set_mem (h : Score e) (S : Set X) : (∫ x in S, e x ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg h.pos,?_⟩
  refine (integral_mono (h.int (μ.restrict S)) (integrable_const (1:ℝ)) h.bound).trans ?_
  simpa [setIntegral_const] using (measureReal_le_one (μ := μ) (s := S))

theorem Score.density_le (h : Score e) : μ.withDensity (fun x => ENNReal.ofReal (e x)) ≤ μ :=
  (withDensity_mono (g := 1) (Eventually.of_forall fun x =>
    ENNReal.ofReal_le_one.mpr (h.bound x))).trans_eq withDensity_one

theorem Score.density (h : Score e) {S : Set X} (hs : MeasurableSet S) :
    μ.withDensity (fun x => ENNReal.ofReal (e x)) S = ENNReal.ofReal (∫ x in S, e x ∂μ) := by
  rw [withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal (h.int _)
    (Eventually.of_forall h.pos)]

end

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {e g : X → ℝ}

theorem score_order (he : Score e) (hg : Score g)
    (h : ∀ S : Clopens X, (∫ x in (S : Set X), e x ∂μ) ≤ ∫ x in (S : Set X), g x ∂μ) :
    e ≤ᵐ[μ] g := by
  haveI := isFiniteMeasure_of_le μ (hg.density_le μ)
  have hn : μ.withDensity (fun x => ENNReal.ofReal (e x)) ≤
      μ.withDensity (fun x => ENNReal.ofReal (g x)) := by
    apply measure_order
    intro S hs
    rw [he.density μ hs.isOpen.measurableSet,hg.density μ hs.isOpen.measurableSet]
    exact ENNReal.ofReal_le_ofReal (h ⟨S,hs⟩)
  apply ae_le_of_forall_setIntegral_le (he.int _) (hg.int _)
  intro S hs _
  have hl := hn S
  rw [he.density μ hs,hg.density μ hs] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (hg.set_mem μ S).1).mp hl

def record (μ : Measure X) [IsProbabilityMeasure μ] (e : X → ℝ) (h : Score e) : Values X :=
  fun S => ⟨∫ x in (S : Set X), e x ∂μ,h.set_mem μ S⟩

theorem record_mem (h : Score e) : record μ e h ∈ body μ := by
  refine ⟨_,h.density_le μ,fun S hs => ?_⟩
  rw [amount,dif_pos hs,h.density μ hs.isOpen.measurableSet]
  rfl

theorem realize {p : Values X} (hp : p ∈ body μ) :
    ∃ e : X → ℝ, Score e ∧ ∀ S : Clopens X,
      (∫ x in (S : Set X), e x ∂μ) = (p S).val := by
  obtain ⟨ν,hν,ha⟩ := hp
  haveI := isFiniteMeasure_of_le μ hν
  let e := fun x => min (ν.rnDeriv μ x).toReal 1
  have he : Score e := ⟨(ν.measurable_rnDeriv μ).ennreal_toReal.min measurable_const,
    fun _ => le_min ENNReal.toReal_nonneg zero_le_one,fun _ => min_le_right _ _⟩
  refine ⟨e,he,fun S => ?_⟩
  have hu : e =ᵐ[μ] fun x => (ν.rnDeriv μ x).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hν] with x hx
    exact min_eq_left ((ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one)
  rw [integral_congr_ae (ae_restrict_of_ae hu),
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hν),
    measureReal_def,← ha _ S.isClopen,amount,dif_pos S.isClopen]
  exact ENNReal.toReal_ofReal (p S).property.1

#print axioms realize
#print axioms score_order
end Estimates

end Martin
end
