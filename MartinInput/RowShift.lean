-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Cuts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A one-row perturbation

In uniform coordinates the map is linear on each half of the unit
interval. For a fixed source point in the interior, a uniform parameter
gives an absolutely continuous distribution. For a fixed parameter,
the inverse relation has a uniform measure bound.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace Cuts
open Least

abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

theorem cut_preserves (μ : Measure Tape) [IsProbabilityMeasure μ] [NoAtoms μ] :
    MeasurePreserving (cut μ) μ unitLaw := by
  refine ⟨(cut_ct μ).measurable,Measure.ext_of_Iic _ _ fun s => ?_⟩
  rw [Measure.map_apply (cut_ct μ).measurable measurableSet_Iic,unitLaw,
    Measure.restrict_apply measurableSet_Iic]
  have he : Iic s ∩ Icc (0:ℝ) 1 = Icc 0 (min s 1) := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [he,Real.volume_Icc,sub_zero]
  rcases lt_or_ge s 0 with h|h
  · have he : cut μ ⁻¹' Iic s = ∅ := eq_empty_of_forall_notMem
      fun y hy => not_lt.mpr hy (h.trans_le (cut_mem μ y).1)
    rw [he,measure_empty,ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans h.le)]
  rcases le_total s 1 with ht|ht
  · rw [min_eq_left ht]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal h]
    exact (distribution μ ⟨h,ht⟩).1
  · have he : cut μ ⁻¹' Iic s = univ :=
      eq_univ_of_forall fun y => (cut_mem μ y).2.trans ht
    rw [he,measure_univ,min_eq_right ht,ENNReal.ofReal_one]

theorem quantile_preserves (μ : Measure Tape) [IsProbabilityMeasure μ] [NoAtoms μ] :
    MeasurePreserving (quantile μ) unitLaw μ := by
  refine ⟨quantile_meas μ,?_⟩
  rw [← (cut_preserves μ).map_eq,
    Measure.map_map (quantile_meas μ) (cut_ct μ).measurable]
  exact (transport μ μ).map_eq

theorem cut_le_volume (S : Set ℝ) : coin (cut coin ⁻¹' S) ≤ volume S := by
  apply le_trans (Measure.le_map_apply (cut_ct coin).measurable.aemeasurable S)
  rw [(cut_preserves coin).map_eq]
  exact Measure.restrict_le_self S

theorem volume_quantile {B : Set Tape} (hb : MeasurableSet B) :
    volume (quantile coin ⁻¹' B ∩ Icc 0 1) = coin B := by
  rw [← Measure.restrict_apply (hb.preimage (quantile_meas coin))]
  exact (quantile_preserves coin).measure_preimage hb.nullMeasurableSet

def Regular (x : Tape) :=
  cut coin x ∉ badValues coin ∧ 0 < cut coin x ∧ cut coin x < 1

theorem regular_ae : ∀ᵐ x ∂coin, Regular x := by
  have h0 : ∀ᵐ x ∂coin, cut coin x ≠ 0 := by simpa [ae_iff] using fiber_null coin 0
  have h1 : ∀ᵐ x ∂coin, cut coin x ≠ 1 := by simpa [ae_iff] using fiber_null coin 1
  filter_upwards [ae_good_value coin,h0,h1] with x hx hx0 hx1
  exact ⟨hx,lt_of_le_of_ne (cut_mem coin x).1 (Ne.symm hx0),
    lt_of_le_of_ne (cut_mem coin x).2 hx1⟩

theorem regular_strict {x y} (hy : Regular y) (h : Before x y) :
    cut coin x < cut coin y := lt_of_le_of_ne (cut_mono coin h)
      (fun he => h.ne (good_value coin hy.1 he))

theorem before_of_cut_lt {μ : Measure Tape} [IsProbabilityMeasure μ] {x y}
    (h : cut μ x < cut μ y) : Before x y :=
  (before_or (fun e : x = y => h.ne (congrArg _ e))).resolve_right
    (fun he => h.not_ge (cut_mono μ he))

def tilt (s u : ℝ) := u + (s-1/2) * min u (1-u)

theorem tilt_strict {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : StrictMono (tilt s) := by
  have h₁ : StrictMono (fun x : ℝ => x + (s-1/2)*x) := by
    intro x y h
    dsimp
    nlinarith [mul_pos (show 0 < 1+(s-1/2) by linarith [hs.1]) (sub_pos.mpr h)]
  have h₂ : StrictMono (fun x : ℝ => x + (s-1/2)*(1-x)) := by
    intro x y h
    dsimp
    nlinarith [mul_pos (show 0 < 1-(s-1/2) by linarith [hs.2]) (sub_pos.mpr h)]
  intro x y h
  unfold tilt
  rcases le_total y (1-y) with hy|hy
  · rw [min_eq_left hy,min_eq_left (show x ≤ 1-x by linarith)]
    exact h₁ h
  rw [min_eq_right hy]
  rcases le_total (1-x) x with hx|hx
  · rw [min_eq_right hx]
    exact h₂ h
  · rw [min_eq_left hx]
    have a := h₁.monotone (show x ≤ 1/2 by linarith)
    have b := h₂.monotone (show 1/2 ≤ y by linarith)
    rcases lt_or_eq_of_le (show x ≤ 1/2 by linarith) with hx'|rfl
    · have h' := h₁ hx'
      linarith
    · have h' := h₂ h
      linarith

def Shift (r m z : Tape) := cut coin m = tilt (cut coin r) (cut coin z)

theorem shift_closed : IsClosed {q : (Tape × Tape) × Tape | Shift q.1.1 q.1.2 q.2} := by
  have h := cut_ct coin
  unfold Shift tilt
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem shift_order {r m z m' z'} (hz : Regular z) (h : Shift r m z)
    (h' : Shift r m' z') (hl : Before z' z) : Before m' m := by
  apply before_of_cut_lt (μ := coin)
  rw [show cut coin m = _ from h,show cut coin m' = _ from h']
  exact tilt_strict (cut_mem coin r) (regular_strict hz hl)

theorem tilt_onto (s : ℝ) {u} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ v ∈ Icc (0:ℝ) 1, tilt s v = u := by
  have h : Continuous (tilt s) := by unfold tilt; fun_prop
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) h.continuousOn
  simpa [tilt] using hu

theorem inverse_cost {a c : ℝ} (ha : 0 < a) (hb : a ≤ 2) (Q : Set ℝ) :
    volume ((fun x => (x-c)/a) ⁻¹' Q) ≤ 2 * volume Q := by
  have he : (fun x => (x-c)/a) = (fun x => a⁻¹*x) ∘ (fun x => x + -c) := by
    ext x
    simp [sub_eq_add_neg,div_eq_mul_inv,mul_comm]
  rw [he,preimage_comp,measure_preimage_add_right,
    Real.volume_preimage_mul_left (inv_ne_zero ha.ne'),inv_inv,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal hb) bot_le

theorem tilt_image_bound {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (Q : Set ℝ) :
    volume (tilt s '' Q) ≤ 4 * volume Q := by
  let a := 1 + (s-1/2)
  let b := 1 - (s-1/2)
  have ha : 0 < a := by unfold a; linarith [hs.1]
  have hb : 0 < b := by unfold b; linarith [hs.2]
  let A := (fun x => (x-0)/a) ⁻¹' Q
  let B := (fun x => (x-(s-1/2))/b) ⁻¹' Q
  have h : tilt s '' Q ⊆ A ∪ B := by
    rintro _ ⟨x,hx,rfl⟩
    rcases le_total x (1-x) with he|he
    · left
      change (tilt s x - 0) / a ∈ Q
      rw [show (tilt s x - 0) / a = x from (div_eq_iff ha.ne').mpr
        (by rw [tilt,min_eq_left he]; unfold a; ring)]
      exact hx
    · right
      change (tilt s x - (s-1/2)) / b ∈ Q
      rw [show (tilt s x - (s-1/2)) / b = x from (div_eq_iff hb.ne').mpr
        (by rw [tilt,min_eq_right he]; unfold b; ring)]
      exact hx
  have hA : volume A ≤ 2 * volume Q := inverse_cost ha (by unfold a; linarith [hs.2]) _
  have hB : volume B ≤ 2 * volume Q := inverse_cost hb (by unfold b; linarith [hs.1]) _
  apply (measure_mono h).trans
  apply (measure_union_le A B).trans
  apply (add_le_add hA hB).trans
  rw [← add_mul]
  norm_num

theorem shift_bound (r) {U : Set Tape} (hu : MeasurableSet U) :
    coin {m | ∀ z, Shift r m z → z ∈ U} ≤ 4 * coin U := by
  let Q := quantile coin ⁻¹' U ∩ Icc (0 : ℝ) 1
  have h : {m | ∀ z, Shift r m z → z ∈ U} ⊆ cut coin ⁻¹' (tilt (cut coin r) '' Q) := by
    intro m hm
    obtain ⟨v,hv,he⟩ := tilt_onto (cut coin r) (cut_mem coin m)
    refine ⟨v,⟨hm (quantile coin v) ?_,hv⟩,he⟩
    rw [Shift,cut_quantile coin hv,he]
  have he : volume Q = coin U := volume_quantile hu
  exact (measure_mono h).trans ((cut_le_volume _).trans
    ((tilt_image_bound (cut_mem coin r) Q).trans (by rw [he])))

theorem shift_diffuse {z : Tape} (hz : Regular z) {B : Set Tape} (hb : MeasurableSet B)
    (h0 : coin B = 0) :
    ∀ᵐ r ∂coin, ∀ m, Regular m → Shift r m z → m ∉ B := by
  let a := min (cut coin z) (1 - cut coin z)
  have ha : 0 < a := lt_min hz.2.1 (sub_pos.mpr hz.2.2)
  let Q := quantile coin ⁻¹' B ∩ Icc (0:ℝ) 1
  have hQ : volume Q = 0 := (volume_quantile hb).trans h0
  have h : volume ((fun s => tilt s (cut coin z)) ⁻¹' Q) = 0 := by
    have he : (fun s => tilt s (cut coin z)) = (fun x => cut coin z + x) ∘
        (fun x => x * a) ∘ (fun s => s + -(1/2)) := by
      funext s
      simp only [tilt,a,sub_eq_add_neg,Function.comp_apply]
    rw [he,preimage_comp,preimage_comp,measure_preimage_add_right,
      Real.volume_preimage_mul_right ha.ne',measure_preimage_add,hQ,mul_zero]
  rw [ae_iff]
  apply measure_mono_null _ (nonpos_iff_eq_zero.mp ((cut_le_volume _).trans h.le))
  intro r hr
  simp only [not_forall,_root_.not_imp,not_not] at hr
  obtain ⟨m,hm,he,hb'⟩ := hr
  change tilt (cut coin r) (cut coin z) ∈ Q
  rw [← show cut coin m = _ from he]
  refine ⟨?_,cut_mem coin m⟩
  change quantile coin (cut coin m) ∈ B
  rwa [good_value coin hm.1 (cut_quantile coin (cut_mem coin m))]

#print axioms shift_bound
#print axioms shift_diffuse

end Cuts

end Martin
end
