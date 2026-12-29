-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Names
import RefineOpen
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-! # Clopen coordinates for dominated measures

On compact zero-dimensional spaces the clopen values of measures
dominated by a fixed probability form a closed set. Finite additivity
passes to the limit. Compactness supplies countable subadditivity.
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

theorem measure_order {ν μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ S, IsClopen S → ν S ≤ μ S) : ν ≤ μ := by
  apply Measure.le_iff.mpr
  intro S _
  rw [measure_eq_iInf_isOpen S μ]
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun ho => ?_
  obtain ⟨V,hV,hM,e⟩ := clopen_approx ho
  refine (measure_mono hU).trans ?_
  rw [← e]
  exact le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop hM)
    (tendsto_measure_iUnion_atTop hM) (Eventually.of_forall fun n => h _ (hV n))

abbrev Values (X : Type) [TopologicalSpace X] := Box (Clopens X)

def amount (p : Values X) (S : Set X) : ℝ≥0∞ :=
  if h : IsClopen S then ENNReal.ofReal (p ⟨S,h⟩).val else 0

theorem amount_ct (S : Set X) : Continuous fun p : Values X => amount p S := by
  by_cases h : IsClopen S
  · simp only [amount,dif_pos h]
    exact ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply _))
  · simp only [amount,dif_neg h]
    exact continuous_const

def body (μ : Measure X) := {p : Values X | ∃ ν : Measure X, ν ≤ μ ∧
  ∀ S, IsClopen S → amount p S = ν S}

theorem ring_clopens : IsSetSemiring {S : Set X | IsClopen S} :=
  IsSetRing.isSetSemiring ⟨isClopen_empty,fun _ _ h k => IsClopen.union h k,
    fun _ _ h k => IsClopen.diff h k⟩

theorem sigma_clopens (m : AddContent {S : Set X | IsClopen S}) :
    m.IsSigmaSubadditive := by
  intro f hf hu
  have he : IsClopen (⋃ i, f i) := hu
  obtain ⟨I,hI⟩ := he.isClosed.isCompact.elim_finite_subcover f
    (fun i => (show IsClopen (f i) from hf i).isOpen) (Subset.refl _)
  have hss : ↑(I.image f) ⊆ {S : Set X | IsClopen S} := by
    intro S h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hf i
  refine (addContent_le_sum_of_subset_sUnion ring_clopens hss hu ?_).trans ?_
  · simpa only [Finset.coe_image,sUnion_image] using hI
  · exact (Finset.sum_image_le_of_nonneg (fun _ _ => bot_le)).trans (ENNReal.sum_le_tsum I)

variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem body_closed : IsClosed (body μ) := by
  apply isClosed_of_closure_subset
  intro p hp
  have extend : ∀ {P : Values X → Prop}, IsClosed {q | P q} →
      (∀ q ∈ body μ, P q) → P p :=
    fun {P} hc h => closure_minimal (t := {q | P q}) (fun q hq => h q hq) hc hp
  let m : AddContent {S : Set X | IsClopen S} := {
    toFun := amount p
    empty' := by
      apply extend (P := fun q => amount q ∅ = 0) (isClosed_eq (amount_ct _) continuous_const)
      rintro q ⟨ν,_,hν⟩
      rw [hν ∅ isClopen_empty,measure_empty]
    sUnion' := by
      intro I hI hd hu
      apply extend (P := fun q => amount q (⋃₀ I) = ∑ S ∈ I, amount q S)
        (isClosed_eq (amount_ct _) (continuous_finset_sum I (fun i _ => amount_ct i)))
      rintro q ⟨ν,_,hν⟩
      rw [hν _ hu,sUnion_eq_biUnion]
      exact (measure_biUnion_finset hd
        (fun i hi => (show IsClopen i from hI hi).isOpen.measurableSet)).trans
          (Finset.sum_congr rfl fun i hi => (hν i (hI hi)).symm) }
  let ν := m.measure ring_clopens clopens_generate.le (sigma_clopens m)
  have he : ∀ S, IsClopen S → amount p S = ν S := fun _ h =>
    (m.measure_eq ring_clopens clopens_generate (sigma_clopens m) h).symm
  refine ⟨ν,measure_order fun S h => ?_,he⟩
  rw [← he _ h]
  apply extend (P := fun q => amount q S ≤ μ S) (isClosed_le (amount_ct _) continuous_const)
  rintro q ⟨ξ,hξ,he'⟩
  rw [he' S h]
  exact hξ S

#print axioms body_closed
end Estimates

end Martin
end
