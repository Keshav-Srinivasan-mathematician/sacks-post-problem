-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import ML

/-! # Interchanging a random parameter and a random point

Only the two displayed directions of relative randomness are needed.
The exceptional levels may depend on the point, while the cone for
each assertion is fixed in advance.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace ML

theorem open_measure {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure Y) [ν.InnerRegular]
    {A : Set (X × Y)} (h : IsOpen A) (b : ℝ≥0∞) :
    IsOpen {x | b < ν {y | (x,y) ∈ A}} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hm : MeasurableSet {y | (x,y) ∈ A} :=
    (h.preimage (continuous_const.prodMk continuous_id)).measurableSet
  obtain ⟨K,hK,hc,hp⟩ := hm.exists_lt_isCompact (μ := ν) hx
  have hs : {x} ×ˢ K ⊆ A := by
    rintro ⟨x',y⟩ ⟨he,hy⟩
    change x' = x at he
    subst x'
    exact hK hy
  obtain ⟨u,v,hu,_,hx',hv,h⟩ := generalized_tube_lemma isCompact_singleton hc h hs
  exact ⟨u,fun w hw => hp.trans_le (measure_mono fun y hy => h ⟨hw,hv hy⟩),hu,hx' rfl⟩

theorem swap_cost {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set (Y × Z)} (h : MeasurableSet A) {n : ℕ}
    (hs : ∀ z, μ {y | (y,z) ∈ A} ≤ cost (n+n)) :
    μ {y | cost n < ν {z | (y,z) ∈ A}} ≤ cost n := by
  apply (ENNReal.mul_le_mul_left (cost_pos n).ne' (cost_ne_top _)).mp
  have h₁ := mul_meas_ge_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := ν) h) (cost n)
  rw [← Measure.prod_apply h,Measure.prod_apply_symm h] at h₁
  refine le_trans ?_ (h₁.trans ?_)
  · apply (ENNReal.mul_le_mul_left (cost_pos n).ne' (cost_ne_top _)).mpr
    apply measure_mono
    intro y hy
    exact (show cost n < ν (Prod.mk y ⁻¹' A) from hy).le
  calc
    _ ≤ ∫⁻ _ : Z, cost (n+n) ∂ν := lintegral_mono fun z => hs z
    _ = _ := by rw [lintegral_const,measure_univ,mul_one,cost_add]

variable {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem swap_test {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] [ν.InnerRegular]
    (A : ℕ → Set ((Tape × Y) × Z)) (ho : ∀ n, IsOpen (A n))
    (hs : ∀ n x z, μ {y | ((x,y),z) ∈ A n} ≤ cost (n+n)) :
    Cone fun x => ∀ y, Good μ x y →
      ∀ᶠ n in atTop, ν {z | ((x,y),z) ∈ A n} ≤ cost n := by
  let U := fun n => {p : Tape × Y | cost n < ν {z | (p,z) ∈ A n}}
  have h : ∀ n x, μ {y | (x,y) ∈ U n} ≤ cost n := by
    intro n x
    let f := fun q : Y × Z => ((x,q.1),q.2)
    have hf : Continuous f := by unfold f; fun_prop
    exact swap_cost μ ν ((ho n).preimage hf).measurableSet (hs n x)
  apply (eventually_test μ U (fun n => open_measure _ (ho n) _) h).mono
  exact fun x hx y hy => (hx x le_rfl y hy).mono fun n hn => not_lt.mp hn

theorem good_after_join :
    Cone fun x => ∀ y, Good μ x y → ∀ᵐ r ∂coin, Good μ (weave x r) y := by
  let A := fun n => {q : (Tape × Y) × Tape | (weave q.1.1 q.2,q.1.2) ∈ universal μ (n+n)}
  have h : ∀ n, IsOpen (A n) := fun n => (universal_open _ _).preimage
    ((weave_ct (by fun_prop) continuous_snd).prodMk (by fun_prop))
  apply (swap_test μ coin A h (fun n x r => universal_bound μ (n+n) (weave x r))).mono
  intro x hx y hy
  rw [ae_iff,← nonpos_iff_eq_zero]
  apply ge_of_tendsto cost_lim
  filter_upwards [hx y hy] with n hn
  apply le_trans _ hn
  exact measure_mono fun r hr => by_contra fun h => hr (good_of_miss h)

/-- The tape d y is a continuous name for the point y. -/
theorem reverse_join [μ.InnerRegular] {d : Y → Tape} (hd : Continuous d) :
    Cone fun x => ∀ r, Good coin x r → ∀ y, Good μ (weave x r) y →
      Good coin (weave x (d y)) r := by
  let S := fun n => {p : Tape × Y | (weave (even p.1) (d p.2),odd p.1) ∈ universal coin (n+n)}
  have ho : ∀ n, IsOpen (S n) := fun n => (universal_open _ _).preimage
    ((weave_ct (even_ct.comp continuous_fst) (hd.comp continuous_snd)).prodMk
      (odd_ct.comp continuous_fst))
  let A := fun n => {q : (Tape × Tape) × Y | (weave q.1.1 q.1.2,q.2) ∈ S n}
  have ha : ∀ n, IsOpen (A n) := fun n => (ho n).preimage
    ((weave_ct (by fun_prop) (by fun_prop)).prodMk continuous_snd)
  have hm : ∀ n x y, coin {r | ((x,r),y) ∈ A n} ≤ cost (n+n) := by
    intro n x y
    simpa only [A,S,mem_setOf_eq,even_weave,odd_weave] using
      universal_bound coin (n+n) (weave x (d y))
  have h1 := swap_test coin μ A ha hm
  have h2 := eventually_test μ (fun n => OpenCodes.clip μ (cost n) (S n))
    (fun n => OpenCodes.clip_open _ _ _ (ho n)) (fun _ => OpenCodes.clip_bound _ _ _)
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  refine ⟨weave a b,?_⟩
  intro x hx r hr y hy
  have h3 := ha x ((left _ _).trans hx) r hr
  have h4 := hb (weave x r) (((right _ _).trans hx).trans (left x r)) _ le_rfl y hy
  obtain ⟨n,hn,h'⟩ := (h3.and h4).exists
  have hn' : (weave x r,y) ∉ S n :=
    fun h => h' (OpenCodes.clip_keep _ _ _ (ho n) hn h)
  simp only [S,mem_setOf_eq,even_weave,odd_weave] at hn'
  exact good_of_miss hn'

#print axioms good_after_join
#print axioms reverse_join
end ML

end Martin
end
