-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import LexMin

/-! # Distribution functions on ordered binary tapes

The left cut of x is the probability of the tapes lexicographically
strictly before x. For an atomless law it is continuous. This works
directly on the compact tape space, with no choice of binary expansion
at a dyadic point.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace Least

variable {I : Type} [LinearOrder I] {x y z : Cube I}

theorem Before.trans (a : Before x y) (b : Before y z) : Before x z := by
  obtain ⟨i,hi,hx,hy⟩ := a
  obtain ⟨j,hj,hy',hz⟩ := b
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨i,fun k hk => (hi k hk).trans (hj k (hk.trans h)),hx,(hj _ h).symm.trans hy⟩
  · exact (Bool.false_ne_true (hy'.symm.trans hy)).elim
  · exact ⟨j,fun k hk => (hi k (hk.trans h)).trans (hj k hk),(hi _ h).trans hy',hz⟩

theorem Before.ne (a : Before x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i,_,h,h'⟩ := a
  exact Bool.false_ne_true (h.symm.trans h')

theorem Before.asymm (a : Before x y) : ¬ Before y x := fun h => (a.trans h).ne rfl

theorem before_open : IsOpen {q : Tape × Tape | Before q.1 q.2} := by
  apply isOpen_prod_iff.mpr
  rintro x y ⟨i,hi,hx,hy⟩
  refine ⟨Cyl.cell (i+1) x,Cyl.cell (i+1) y,Cyl.cell_open _ _,Cyl.cell_open _ _,
    Cyl.mem _ _,Cyl.mem _ _,?_⟩
  rintro ⟨x',y'⟩ ⟨hx',hy'⟩
  exact ⟨i,fun j hj => (hx' j (by omega)).trans ((hi _ hj).trans (hy' j (by omega)).symm),
    (hx' i (by omega)).trans hx,(hy' i (by omega)).trans hy⟩

theorem before_max {K : Set Tape} (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, ¬ Before x y := by
  let f := fun y : Tape => fun i => !(y i)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hmax⟩ := (minimum (hk.image hf) (hn.image f)).1
  refine ⟨x,hx,fun y hy h => ?_⟩
  apply (minimum (hk.image hf) (hn.image f)).2 _ (mem_image_of_mem _ hy)
  rw [← hmax]
  obtain ⟨i,hi,hx,hy⟩ := h
  exact ⟨i,fun j hj => by simp only [f,hi j hj],by simp [f,hy],by simp [f,hx]⟩

end Least

namespace Cuts
open Least

def leftOf (x : Tape) := {y | Before y x}
def rightOf (x : Tape) := {y | Before x y}

theorem left_open (x) : IsOpen (leftOf x) :=
  before_open.preimage (continuous_id.prodMk continuous_const)

theorem right_open (x) : IsOpen (rightOf x) :=
  before_open.preimage (continuous_const.prodMk continuous_id)

variable (μ : Measure Tape) [IsProbabilityMeasure μ] [NoAtoms μ]

def cut (μ : Measure Tape) (x) := μ.real (leftOf x)

omit [NoAtoms μ] in
theorem cut_mem (x) : cut μ x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

omit [NoAtoms μ] in
theorem cut_mono {x y} (h : Before x y) : cut μ x ≤ cut μ y :=
  measureReal_mono (fun _ ha => Before.trans ha h)

omit [IsProbabilityMeasure μ] in
theorem except_eq (x : Tape) : ∀ᵐ y ∂μ, y ≠ x := by simp [ae_iff]

theorem cut_compl (x) : μ.real (rightOf x) = 1 - cut μ x := by
  have he : rightOf x =ᵐ[μ] (leftOf x)ᶜ := by
    filter_upwards [except_eq μ x] with y hy
    apply propext
    exact ⟨fun h => Before.asymm h,fun h => (before_or hy).resolve_left h⟩
  rw [measureReal_congr he,measureReal_compl (left_open x).measurableSet,measureReal_univ_eq_one]
  rfl

omit [NoAtoms μ] in
theorem open_mass {X : Type} [TopologicalSpace X] {A : Set (X × Tape)} (ha : IsOpen A) (b : ℝ) :
    IsOpen {x | b < μ.real {y | (x,y) ∈ A}} := by
  by_cases hb : 0 ≤ b
  · simp only [measureReal_def,← ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top μ _)]
    exact ML.open_measure _ ha _
  · have he : {x | b < μ.real {y | (x,y) ∈ A}} = univ :=
      eq_univ_of_forall fun x => (not_le.mp hb).trans_le measureReal_nonneg
    rw [he]
    exact isOpen_univ

theorem cut_ct : Continuous (cut μ) := by
  rw [continuous_iff_lower_upperSemicontinuous,lowerSemicontinuous_iff_isOpen_preimage,
    upperSemicontinuous_iff_isOpen_preimage]
  refine ⟨fun b => open_mass μ (before_open.preimage continuous_swap) b,fun b => ?_⟩
  have he : cut μ ⁻¹' Iio b = {x | 1-b < μ.real (rightOf x)} := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_setOf_eq,cut_compl]
    constructor <;> intro h <;> linarith
  rw [he]
  exact open_mass μ before_open _

omit [IsProbabilityMeasure μ] [NoAtoms μ] in
theorem bottom_cut : ∃ x, cut μ x = 0 := by
  let x : Tape := fun _ => false
  have h : leftOf x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨i,_,_,hi⟩
    exact Bool.false_ne_true hi
  exact ⟨x,by rw [cut,h]; simp⟩

theorem top_cut : ∃ x, cut μ x = 1 := by
  let x : Tape := fun _ => true
  have h : rightOf x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨i,_,hi,_⟩
    exact Bool.false_ne_true hi.symm
  have he := cut_compl μ x
  rw [h,measureReal_empty] at he
  exact ⟨x,by linarith⟩

theorem distribution {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    μ.real (cut μ ⁻¹' Iic s) = s ∧ ∃ x, cut μ x = s := by
  obtain ⟨a,ha⟩ := bottom_cut μ
  obtain ⟨b,hb⟩ := top_cut μ
  let K := cut μ ⁻¹' Iic s
  let L := cut μ ⁻¹' Ici s
  have hk : IsCompact K := (isClosed_Iic.preimage (cut_ct μ)).isCompact
  have hl : IsCompact L := (isClosed_Ici.preimage (cut_ct μ)).isCompact
  obtain ⟨u,hu,hm⟩ := before_max hk ⟨a,ha.le.trans hs.1⟩
  let v := pick L
  have hv : Minimum L v := minimum hl ⟨b,hs.2.trans hb.ge⟩
  have he : K =ᵐ[μ] leftOf u := by
    filter_upwards [except_eq μ u] with y hy
    apply propext
    exact ⟨fun h => (before_or hy).resolve_right (hm y h),
      fun h => (cut_mono μ h).trans hu⟩
  have hsub : leftOf v ⊆ K := by
    intro y hy
    change cut μ y ≤ s
    exact le_of_not_ge (fun hn => hv.2 y hn hy)
  have hvs : s ≤ cut μ v := hv.1
  have eq : μ.real K = cut μ u := measureReal_congr he
  have hs' : s ≤ μ.real K := hvs.trans (measureReal_mono hsub)
  have hle : cut μ u ≤ s := hu
  exact ⟨le_antisymm (eq.le.trans hle) hs',u,le_antisymm hle (hs'.trans eq.le)⟩

theorem same_law (ν : Measure Tape) [IsProbabilityMeasure ν] [NoAtoms ν] :
    μ.map (cut μ) = ν.map (cut ν) := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (cut_ct μ).measurable measurableSet_Iic,
    Measure.map_apply (cut_ct ν).measurable measurableSet_Iic]
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
      ((distribution μ hx).1.trans (distribution ν hx).1.symm)
  · rcases lt_or_ge x 0 with h|h
    · have he : ∀ ρ : Measure Tape, ∀ [IsProbabilityMeasure ρ], cut ρ ⁻¹' Iic x = ∅ :=
        fun ρ _ => eq_empty_of_forall_notMem fun y hy => not_lt.mpr hy
          (h.trans_le (cut_mem ρ y).1)
      rw [he,he,measure_empty,measure_empty]
    · have ht : 1 ≤ x := le_of_not_ge (fun hh => hx ⟨h,hh⟩)
      have he : ∀ ρ : Measure Tape, ∀ [IsProbabilityMeasure ρ], cut ρ ⁻¹' Iic x = univ :=
        fun ρ _ => eq_univ_of_forall fun y => (cut_mem ρ y).2.trans ht
      rw [he,he,measure_univ,measure_univ]

#print axioms distribution

theorem fiber_null (s : ℝ) : μ {x | cut μ x = s} = 0 := by
  let H := {x | cut μ x = s}
  by_cases h : H.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hs : s ∈ Icc (0:ℝ) 1 := (show cut μ x = s from hx) ▸ cut_mem μ x
    have hb : μ.real H ≤ s := by
      rw [← (distribution μ hs).1]
      refine measureReal_mono ?_
      exact fun y hy => (show cut μ y = s from hy).le
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    change μ.real H = 0
    by_contra hn
    have hp : 0 < μ.real H := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    let t := s - μ.real H / 2
    have ht : t ∈ Icc (0:ℝ) 1 := by
      change 0 ≤ t ∧ t ≤ 1
      dsimp [t]
      constructor <;> linarith [hs.2]
    have hl : t < s := by unfold t; linarith
    have hd : Disjoint H (cut μ ⁻¹' Iic t) := Set.disjoint_left.mpr fun _ he hy =>
      not_lt.mpr (show s ≤ t by rw [← show _ = s from he]; exact hy) hl
    have ha : μ.real (H ∪ cut μ ⁻¹' Iic t) ≤ μ.real (cut μ ⁻¹' Iic s) := by
      refine measureReal_mono ?_
      exact union_subset (fun y hy => (show cut μ y = s from hy).le) (preimage_mono (Iic_subset_Iic.mpr hl.le))
    rw [measureReal_union hd (measurableSet_Iic.preimage (cut_ct μ).measurable),
      (distribution μ ht).1,(distribution μ hs).1] at ha
    unfold t at ha
    linarith
  · change μ H = 0
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]

instance cut_noAtoms : NoAtoms (μ.map (cut μ)) where
  measure_singleton x := by
    rw [Measure.map_apply (cut_ct μ).measurable (measurableSet_singleton _)]
    exact fiber_null _ _

/-- Values with more than one name are confined to cuts at the first
member of one of countably many clopen sets. -/
def badValues (μ : Measure Tape) :=
  range (fun s : Clopens Tape => cut μ (pick (s : Set Tape)))

omit [IsProbabilityMeasure μ] [NoAtoms μ] in
theorem bad_countable : (badValues μ).Countable := by
  letI : Countable (Clopens Tape) := Clopens.countable_iff_secondCountable.mpr inferInstance
  exact countable_range _

omit [NoAtoms μ] in
theorem bad_of_before {x y} (h : Before x y) (he : cut μ x = cut μ y) : cut μ x ∈ badValues μ := by
  obtain ⟨S,⟨hy,hc⟩,hs⟩ := (nhds_basis_clopen y).mem_iff.mp ((right_open x).mem_nhds h)
  have hm := minimum hc.isClosed.isCompact ⟨y,hy⟩
  refine ⟨⟨S,hc⟩,le_antisymm ?_ (cut_mono μ (hs hm.1))⟩
  change cut μ (pick S) ≤ _
  rw [he]
  by_cases hh : pick S = y
  · rw [hh]
  · exact cut_mono μ ((before_or hh).resolve_right (hm.2 y hy))

omit [NoAtoms μ] in
theorem good_value {x y} (h : cut μ x ∉ badValues μ) (he : cut μ y = cut μ x) : y = x := by
  by_contra hn
  rcases before_or hn with h'|h'
  · exact h (he ▸ bad_of_before μ h' he)
  · exact h (bad_of_before μ h' he.symm)

theorem ae_good_value : ∀ᵐ x ∂μ, cut μ x ∉ badValues μ := by
  have h := (bad_countable μ).measure_zero (μ.map (cut μ))
  rw [Measure.map_apply (cut_ct μ).measurable (bad_countable μ).measurableSet] at h
  simpa only [ae_iff,not_not] using h

def quantile (μ : Measure Tape) (s : ℝ) := pick {x | cut μ x = s}

theorem quantile_meas : Measurable (quantile μ) :=
  pick_meas (K := {q : ℝ × Tape | cut μ q.2 = q.1})
    (isClosed_eq ((cut_ct μ).comp continuous_snd) continuous_fst)

theorem cut_quantile {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : cut μ (quantile μ s) = s :=
  pick_mem (isClosed_eq (cut_ct μ) continuous_const).isCompact (distribution μ hs).2

theorem transport (ν : Measure Tape) [IsProbabilityMeasure ν] [NoAtoms ν] :
    MeasurePreserving (quantile ν ∘ cut μ) μ ν := by
  refine ⟨(quantile_meas ν).comp (cut_ct μ).measurable,?_⟩
  rw [← Measure.map_map (quantile_meas ν) (cut_ct μ).measurable,same_law μ ν,
      Measure.map_map (quantile_meas ν) (cut_ct ν).measurable]
  apply Eq.trans _ Measure.map_id
  apply Measure.map_congr
  filter_upwards [ae_good_value ν] with x hx
  exact good_value ν hx (cut_quantile ν (cut_mem ν x))

#print axioms transport

end Cuts

end Martin
end
