-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Noisy

/-! # Turing degrees of the randomized names

The same estimates can be read continuously at the untied comparisons
of a second sample. Two samples with the same parameter consequently
become degree equivalent after adjoining the opposite random tape.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Estimates.Pack
variable {J : Type} (C : Pack J)

def param (t : Tape) : Box J := if h : t ∈ C.domain then C.value ⟨t,h⟩ else 0

theorem param_meas [Countable J] : Measurable C.param :=
  C.value_ct.measurable.dite (g := fun _ => 0) measurable_const C.domain_closed.measurableSet

theorem param_eq {t p} (h : C.Compat t p) : C.param t = p := by
  rw [param,dif_pos (show t ∈ C.domain from ⟨p,h⟩)]
  exact C.value_eq h _

theorem param_comp {X : Type} [TopologicalSpace X] {f : X → Tape} (hf : Continuous f)
    (h : ∀ x, f x ∈ C.domain) : Continuous (fun x => C.param (f x)) := by
  simp only [param,dif_pos (h _)]
  exact C.value_ct.comp (hf.subtype_mk h)

theorem sample_bound {e : Tape → Box J} (he : Continuous e) :
    Cone fun b => ∀ c r, Clean (e c) r →
      degree (C.sample b (e c) r) ≤ degree (weave (weave b c) r) := by
  let D := {x : Tape | Clean (e (odd (even x))) (odd x)}
  let f := fun x : D => C.sample (even (even x.val)) (e (odd (even x.val))) (odd x.val)
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    exact C.sample_ct (even_ct.comp (even_ct.comp continuous_subtype_val)).continuousAt
      (he.comp (odd_ct.comp (even_ct.comp continuous_subtype_val))).continuousAt
      (odd_ct.comp continuous_subtype_val).continuousAt x.property
  obtain ⟨a,ha⟩ := subspace_code hf
  refine ⟨a,fun b hb c r hr => ?_⟩
  let x := weave (weave b c) r
  have hx : x ∈ D := by simpa [D,x] using hr
  have h₀ : degree a ≤ degree x := (hb.trans (left b c)).trans (left _ _)
  have h₁ := (ha ⟨x,hx⟩).trans (merge h₀ le_rfl)
  simpa [f,x] using h₁

theorem resample_bound :
    Cone fun b => ∀ (p : Box J) r s, Clean p s →
      degree (C.sample b p s) ≤ degree (weave (C.sample b p r) s) := by
  let D := {x : Tape | even x ∈ C.domain ∧ Clean (C.param (even x)) (odd x)}
  let f := fun x : D => C.sample (even (even x.val)) (C.param (even x.val)) (odd x.val)
  have ht : Continuous (fun x : D => even x.val) := even_ct.comp continuous_subtype_val
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    exact C.sample_ct (even_ct.comp ht).continuousAt
      (C.param_comp ht (fun y => y.property.1)).continuousAt
      (odd_ct.comp continuous_subtype_val).continuousAt x.property.2
  obtain ⟨a,ha⟩ := subspace_code hf
  refine ⟨a,fun b hb p r s h => ?_⟩
  let x := weave (C.sample b p r) s
  have hk := C.sample_compat b p r
  have he := C.param_eq hk
  have hx : x ∈ D := by
    simp only [D,x,mem_setOf_eq,even_weave,odd_weave,he]
    exact ⟨⟨p,hk⟩,h⟩
  have h₀ : degree a ≤ degree x := (hb.trans (C.base_le b p r)).trans (left _ _)
  have h₁ := (ha ⟨x,hx⟩).trans (merge h₀ le_rfl)
  simpa only [f,x,even_weave,odd_weave,C.base,he] using h₁

theorem switch :
    Cone fun b => ∀ (p : Box J) r s, Clean p r → Clean p s →
      degree (weave (C.sample b p r) s) = degree (weave (C.sample b p s) r) := by
  apply C.resample_bound.mono
  intro b hb p r s hr hs
  exact le_antisymm
    (merge (hb p s r hr) ((C.draw_le b p s).trans (left _ _)))
    (merge (hb p r s hs) ((C.draw_le b p r).trans (left _ _)))

variable [Countable J]

theorem stable_sample {f : Tape → Tape} (hf : Measurable f) (hi : Invariant (Output f))
    (hs : Stable (Output f)) :
    Cone fun b => ∀ p : Box J, ∃ y : Tape,
      ∀ᵐ r ∂coin, degree (f (C.sample b p r)) = degree y := by
  obtain ⟨a,ha⟩ := hs
  apply ((Cone.up a).and C.switch).mono
  rintro b ⟨hb,hx⟩ p
  let t := C.sample b p
  have ht : Measurable t := C.sample_meas measurable_const measurable_const measurable_id
  have he : ∀ r, ∀ᵐ s ∂coin, Output f (weave (t r) s) = Output f (t r) :=
    fun r => ha (t r) (hb.trans (C.base_le b p r))
  have hm : MeasurableSet {q : Tape × Tape |
      Output f (weave (t q.1) q.2) = Output f (t q.1)} :=
    eq_meas (hf.comp ((weave_ct continuous_fst continuous_snd).measurable.comp
      ((ht.comp measurable_fst).prodMk measurable_snd))) (hf.comp (ht.comp measurable_fst))
  have hu : ∀ᵐ s ∂coin, ∀ᵐ r ∂coin, Output f (weave (t r) s) = Output f (t r) :=
    (Measure.ae_ae_comm (p := fun r s => Output f (weave (t r) s) = Output f (t r)) hm).mp
      (Eventually.of_forall he)
  obtain ⟨s,h₁,h₂⟩ := (hu.and (clean_ae p)).exists
  refine ⟨f (t s),?_⟩
  filter_upwards [h₁,he s,clean_ae p] with r hr hs' hr'
  exact hr.symm.trans ((hi (hx p r s hr' h₂)).trans hs')

#print axioms stable_sample
#print axioms sample_bound
end Estimates.Pack

end Martin
end
