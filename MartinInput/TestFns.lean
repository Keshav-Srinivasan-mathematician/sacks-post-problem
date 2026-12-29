-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Rows
import Mathlib.Topology.LocallyConstant.Basic

/-! # Bounded tests and finite observations

Bounded Borel tests let us use real integrals throughout the finite
changes of measure. A locally constant family on a compact space uses
only a finite table of cases.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200


section
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → ℝ} {g : Y → ℝ}

structure TestFn (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C, ∀ x, |f x| ≤ C

namespace TestFn

theorem int [IsFiniteMeasure μ] (hf : TestFn f) : Integrable f μ := by
  obtain ⟨c,hc⟩ := hf.bound
  exact (integrable_const c).mono' hf.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc x)

theorem ct [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] (hf : Continuous f) :
    TestFn f := by
  obtain ⟨c,hc⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨hf.measurable, c, fun x => hc ⟨x,rfl⟩⟩

theorem lc [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (hf : IsLocallyConstant f) : TestFn f := ct hf.continuous

theorem const (c : ℝ) : TestFn (fun _ : X => c) := ⟨measurable_const,|c|,fun _ => le_rfl⟩

theorem comp {p : X → Y} (hg : TestFn g) (hp : Measurable p) :
    TestFn (fun x => g (p x)) := by
  obtain ⟨c,hc⟩ := hg.bound
  exact ⟨hg.meas.comp hp,c,fun x => hc (p x)⟩

theorem add {h : X → ℝ} (hf : TestFn f) (hh : TestFn h) :
    TestFn (fun x => f x + h x) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hh.bound
  exact ⟨hf.meas.add hh.meas,a+b,fun x => (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

theorem sub {h : X → ℝ} (hf : TestFn f) (hh : TestFn h) :
    TestFn (fun x => f x - h x) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hh.bound
  exact ⟨hf.meas.sub hh.meas,a+b,fun x => (abs_sub _ _).trans (add_le_add (ha x) (hb x))⟩

theorem mul {h : X → ℝ} (hf : TestFn f) (hh : TestFn h) :
    TestFn (fun x => f x * h x) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hh.bound
  refine ⟨hf.meas.mul hh.meas,a*b,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))

theorem ind {s : Set X} (hs : MeasurableSet s) : TestFn (s.indicator 1) := by
  refine ⟨measurable_one.indicator hs,1,fun x => ?_⟩
  by_cases h : x ∈ s <;> simp [h]

theorem avg {p : X → Y} (hg : TestFn g) (hp : MeasurePreserving p μ ν) :
    (∫ x, g (p x) ∂μ) = ∫ y, g y ∂ν :=
  (integral_map hp.measurable.aemeasurable hg.meas.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

theorem resample [SFinite μ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : X × Y → X} (hf : TestFn f) (hp : MeasurePreserving p (μ.prod ν) μ) :
    (∫ x, f x ∂μ) = ∫ x, ∫ y, f (p (x,y)) ∂ν ∂μ :=
  (hf.avg hp).symm.trans (integral_prod _ (hf.comp hp.measurable).int)

end TestFn
end

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem lc_curry [CompactSpace Y] {f : X × Y → Z} (hf : IsLocallyConstant f) :
    IsLocallyConstant (fun x y => f (x,y)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ho : IsOpen {q : X × Y | f q = f (x,q.2)} :=
    (hf.prodMk (hf.comp_continuous (continuous_const.prodMk continuous_snd))) {p | p.1 = p.2}
  filter_upwards [(open_forall ho).mem_nhds (show ∀ y : Y, f (x,y) = f (x,y) from fun _ => rfl)]
    with x' hx
  exact funext fun y => hx y

theorem lc_meas [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Z] {A : Type} {a : X → A} {f : A → X → Z} (ha : IsLocallyConstant a)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun x => f (a x) x) := by
  letI := ha.range_finite.countable.to_subtype
  intro s hs
  rw [show (fun x => f (a x) x) ⁻¹' s =
      ⋃ i : range a, {x | a x = i.val} ∩ f i.val ⁻¹' s by
        ext x
        simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
        exact ⟨fun hx => ⟨⟨a x,⟨x,rfl⟩⟩,rfl,hx⟩,
          fun ⟨i,he,h⟩ => by rw [he]; exact h⟩]
  exact MeasurableSet.iUnion fun i =>
    (ha.isClopen_fiber i).isOpen.measurableSet.inter (hf i hs)

theorem lc_cont [TopologicalSpace Z] {A : Type} {a : X → A} {f : A → X → Z}
    (ha : IsLocallyConstant a) (hf : ∀ i, Continuous (f i)) : Continuous (fun x => f (a x) x) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (hf (a x)).continuousAt.congr
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ha x] with y hy
  simp [hy]

end

theorem lc_bits {I Z : Type} {f : Cube I → Z} (hf : IsLocallyConstant f) :
    ∃ s : Finset I, ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y := by
  choose t ht using fun z => Bits.finite_bits (hf.isClopen_fiber z)
  refine ⟨hf.range_finite.toFinset.biUnion t,fun x y h => ?_⟩
  symm
  exact ht (f x) x y (fun i hi => h i (Finset.mem_biUnion.mpr
    ⟨f x,hf.range_finite.mem_toFinset.mpr ⟨x,rfl⟩,hi⟩)) rfl

#print axioms lc_bits

end Martin
end
