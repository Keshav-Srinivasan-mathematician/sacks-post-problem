-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Block

/-! # Approximation and finite choices on the space of bits -/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

open ML

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X]

theorem choose_lc {A : Type} (U : A → Set X) (ho : ∀ a, IsOpen (U a))
    (hc : ∀ x, ∃ a, x ∈ U a) :
    ∃ f : X → A, IsLocallyConstant f ∧ ∀ x, x ∈ U (f x) := by
  obtain ⟨D,hD,hs,hd,ht⟩ := disjoint_refine U ho
  choose f hf using fun x => ht x (hc x)
  refine ⟨f,(IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_,fun x => hs _ (hf x)⟩
  filter_upwards [(hD _).mem_nhds (hf x)] with y hy
  exact hd (hf y) hy

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [SecondCountableTopology X] in
theorem tape_approx [μ.InnerRegularCompactLTTop] [μ.OuterRegular] {f : X → Tape} (hf : Measurable f) (n : ℕ) :
    ∃ G : X → Tape, Continuous G ∧ ∃ U : Set X, IsOpen U ∧ μ U ≤ cost n ∧
      ∀ x ∉ U, G x = f x := by
  let E := fun i => {x | f x i = true}
  have he : ∀ i, MeasurableSet (E i) :=
    fun i => ((measurable_pi_apply i).comp hf) (measurableSet_singleton _)
  choose C hC hδ using fun i => clopen_error (μ := μ) (he i)
    (ENNReal.toReal_pos (cost_pos (n+1+1+i)).ne' (cost_ne_top _))
  let G := fun x : X => fun i => flag (x ∈ C i)
  have hc : Continuous G := by
    apply continuous_pi
    intro i
    rw [continuous_bool_rng true,show (fun x => G x i) ⁻¹' {true} = C i by ext x; simp [G,flag]]
    exact hC i
  have h : μ (⋃ i, symmDiff (E i) (C i)) < cost n := by
    apply lt_of_le_of_lt _ (show cost (n+1) < cost n by
      rw [cost_add]
      simpa using (ENNReal.mul_lt_mul_left (cost_pos n).ne' (cost_ne_top n)).mpr (cost_lt 0))
    rw [← cost_sum (n+1)]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i =>
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (cost_ne_top _)).mp (hδ i))
  obtain ⟨U,hs,hu,hm⟩ := Set.exists_isOpen_lt_of_lt _ _ h
  refine ⟨G,hc,U,hu,hm.le,fun x hx => funext fun i => ?_⟩
  have hn : x ∉ symmDiff (E i) (C i) := fun he => hx (hs (mem_iUnion.mpr ⟨i,he⟩))
  by_cases ht : x ∈ C i
  · have he : x ∈ E i := by_contra fun h => hn (mem_symmDiff.mpr (.inr ⟨ht,h⟩))
    simpa [G,flag,ht] using (show f x i = true from he).symm
  · have he : f x i ≠ true := fun h => hn (mem_symmDiff.mpr (.inl ⟨h,ht⟩))
    simp [G,flag,ht,Bool.eq_false_iff.mpr he]

end

theorem compare_prob {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B E : Set X} (h : ∀ x ∉ E, x ∈ A ↔ x ∈ B) :
    |μ.real A - μ.real B| ≤ μ.real E := by
  have h₁ : A ⊆ B ∪ E := fun x hx => or_iff_not_imp_right.mpr fun hn => (h x hn).mp hx
  have h₂ : B ⊆ A ∪ E := fun x hx => or_iff_not_imp_right.mpr fun hn => (h x hn).mpr hx
  rw [abs_le]
  have he := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
  have he' := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
  constructor <;> linarith

theorem split_atomless (μ : Measure Tape) [IsProbabilityMeasure μ] [NoAtoms μ] :
    ∃ W : Clopens Tape, |μ.real (W : Set Tape) - 1/2| ≤ 1/8 := by
  have hm : MeasurableSet (Cuts.cut μ ⁻¹' Iic (1/2:ℝ)) := measurableSet_Iic.preimage (Cuts.cut_ct μ).measurable
  obtain ⟨V,hV,hδ⟩ := clopen_error (μ := μ) hm (show 0 < (1/8:ℝ) by norm_num)
  refine ⟨⟨V,hV⟩,?_⟩
  have hd := (Cuts.distribution μ (show 1/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)).1
  change |μ.real V - _| ≤ _
  rw [← hd]
  apply le_trans _ hδ
  apply compare_prob
  intro x hx
  rw [mem_symmDiff] at hx
  tauto

namespace Rows
variable {I : Type} [Countable I] [LinearOrder I]

def loud (i : I) (U : Set (Mat I)) :=
  {m | cost 3 < law I {w | splice i m w ∈ U}}

theorem loud_open {U : Set (Mat I)} (hu : IsOpen U) (i : I) :
    IsOpen (loud i U) := open_measure _ (hu.preimage (splice_ct i)) _

theorem loud_small {U : Set (Mat I)} (hu : MeasurableSet U) (i : I) (n : ℕ)
    (hs : law I U ≤ cost (3+n)) : law I (loud i U) ≤ cost n := by
  have h := hu.preimage (splice_ct i).measurable
  apply (ENNReal.mul_le_mul_left (cost_pos 3).ne' (cost_ne_top _)).mp
  have h₁ := mul_meas_ge_le_lintegral (μ := law I)
    (measurable_measure_prodMk_left (ν := law I) h) (cost 3)
  rw [← Measure.prod_apply h,(splice_pmp i).measure_preimage hu.nullMeasurableSet] at h₁
  rw [← cost_add]
  apply le_trans _ (h₁.trans hs)
  apply (ENNReal.mul_le_mul_left (cost_pos 3).ne' (cost_ne_top _)).mpr
  exact measure_mono fun m hm => (show cost 3 < law I {w | splice i m w ∈ U} from hm).le

#print axioms tape_approx
#print axioms split_atomless
end Rows

end Martin
end
