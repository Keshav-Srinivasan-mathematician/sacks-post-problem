-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Degrees
import FixedPointTheorems.apply_cubical_sperner

/-! # Fixed points of a product of closed unit intervals

Apply the finite cubical fixed-point theorem to any finite set of
coordinate equations. Compactness then enforces all the equations.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Estimates
variable {J : Type}

theorem fixed_finset {f : (J → UnitInt) → J → UnitInt} (hf : Continuous f) (s : Finset J) :
    ∃ p, ∀ j ∈ s, f p j = p j := by
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin _
  let extend := fun x : @unit_cube n => fun j : J =>
    if h : j ∈ s then (⟨x.val (e ⟨j,h⟩),x.property.1 _,x.property.2 _⟩ : UnitInt)
    else 0
  have hc : Continuous extend := by
    apply continuous_pi
    intro j
    by_cases h : j ∈ s
    · simp only [extend,dif_pos h]
      exact ((continuous_apply _).comp continuous_subtype_val).subtype_mk _
    · simp only [extend,dif_neg h]
      exact continuous_const
  let project := fun p : J → UnitInt => (⟨fun k => (p (e.symm k)).val,
    fun k => (p (e.symm k)).property.1,fun k => (p (e.symm k)).property.2⟩ : @unit_cube n)
  have hp : Continuous project :=
    (continuous_pi fun k => continuous_subtype_val.comp (continuous_apply _)).subtype_mk _
  let F : C(@unit_cube n,@unit_cube n) :=
    ⟨project ∘ f ∘ extend,hp.comp (hf.comp hc)⟩
  obtain ⟨x,hx⟩ := fixed_point_unit_cube F
  refine ⟨extend x,fun j hj => Subtype.ext ?_⟩
  have hh := congrFun (congrArg Subtype.val hx) (e ⟨j,hj⟩)
  change (f (extend x) (e.symm (e ⟨j,hj⟩))).val = x.val (e ⟨j,hj⟩) at hh
  rw [Equiv.symm_apply_apply] at hh
  convert hh using 1
  simp [extend,hj]

theorem fixed_product {f : (J → UnitInt) → J → UnitInt} (hf : Continuous f) :
    ∃ p, f p = p := by
  let S := fun j => {p | f p j = p j}
  have hc : ∀ j, IsClosed (S j) :=
    fun j => isClosed_eq ((continuous_apply j).comp hf) (continuous_apply _)
  have ht : ∀ s : Finset J, (univ ∩ ⋂ j ∈ s, S j).Nonempty := by
    intro s
    obtain ⟨p,hp⟩ := fixed_finset hf s
    exact ⟨p,mem_univ _,mem_iInter₂.mpr hp⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.inter_iInter_nonempty S hc ht
  exact ⟨p,funext fun j => mem_iInter.mp hp j⟩

#print axioms fixed_product
end Estimates

end Martin
end
