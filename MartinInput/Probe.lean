-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Approx

/-! # Choosing a test from the earlier rows

Approximate the given output once by a continuous function. At each past
for which the conditional approximation error is small, some clopen
test of the output has conditional mean between one quarter and three
quarters. A disjoint open refinement chooses the test locally constantly.
The second observation uses the same test chosen by the first past.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

open ML

theorem lc_family {X A Y : Type} [TopologicalSpace X] {a : X → A}
    {f : A → X → Y} (ha : IsLocallyConstant a) (hf : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun x => f (a x) x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ha x,
    (IsLocallyConstant.iff_eventually_eq _).mp (hf (a x)) x] with y hy hy'
  rw [hy,hy']

def bitVal (P : Prop) : ℝ := if P then 1 else 0

theorem bit_lc {X : Type} [TopologicalSpace X] {P : X → Prop}
    (h : IsClopen {x | P x}) : IsLocallyConstant (fun x => bitVal (P x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : P x
  · filter_upwards [h.isOpen.mem_nhds hx] with y hy
    simp [bitVal,hx,show P y from hy]
  · filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [bitVal,hx,show ¬P y from hy]

theorem bit_int {X : Type} [MeasurableSpace X] (μ : Measure X) {P : X → Prop}
    (h : MeasurableSet {x | P x}) :
    (∫ x, bitVal (P x) ∂μ) = μ.real {x | P x} := by
  rw [← integral_indicator_one h]
  exact integral_congr_ae (Eventually.of_forall fun x => by by_cases hx : P x <;>
    simp [Set.indicator,bitVal,hx])

namespace Rows
variable {I : Type} [LinearOrder I] {i : I}

structure Probe (i : I) where
  H : Mat I → Mat I → ℝ
  lc : IsLocallyConstant (fun q : Mat I × Mat I => H q.1 q.2)
  past : Past i H
  binary : ∀ m z, H m z = 0 ∨ H m z = 1

namespace Probe
variable (P : Probe i)
def B (m) := P.H m m
def p := mean i P.B

theorem B_lc : IsLocallyConstant P.B :=
  P.lc.comp_continuous (continuous_id.prodMk continuous_id)

theorem p_lc : IsLocallyConstant P.p := mean_lc i P.B_lc

theorem p_past : Past i P.p := mean_past _ _

def Fits (P : Probe i) (u : I) := i < u ∧ ∀ m, Past u (P.H m)

theorem fits_large [NoMaxOrder I] (j : I) : ∃ u, j ≤ u ∧ P.Fits u := by
  letI : Nonempty I := ⟨i⟩
  have h : IsLocallyConstant (fun z m => P.H m z) :=
    lc_curry (P.lc.comp_continuous continuous_swap)
  obtain ⟨k,hk⟩ := past_lc h
  obtain ⟨u,hu⟩ := exists_gt (max i (max j k))
  obtain ⟨hi,hj,hk'⟩ := (show i < u ∧ j < u ∧ k < u by simpa only [max_lt_iff] using hu)
  exact ⟨u,hj.le,hi,fun m _ _ he => congrFun (hk.mono hk'.le he) m⟩

theorem B_past {u} (h : P.Fits u) : Past u P.B := by
  intro m z he
  rw [B,B,P.past.mono h.1.le he]
  exact h.2 z he

def Accurate (P : Probe i) (g : Mat I → Tape) (n : ℕ) :=
  ∃ E : Set (Mat I), MeasurableSet E ∧ law I E ≤ 2 * cost n ∧
    (∀ m ∉ E, P.p m ∈ Icc (1/4:ℝ) (3/4)) ∧
    (∀ m ∉ E, ∀ z ∉ E, g m = g z → P.B m = P.H m z)

end Probe

def Diffuse (g : Mat I → Tape) :=
  ∀ (i : I) m y, law I {w | g (splice i m w) = y} = 0

def report (G : Mat I → Tape) (W : Clopens Tape) (m : Mat I) : ℝ := bitVal (G m ∈ W)

omit [LinearOrder I] in
theorem report_lc {G : Mat I → Tape} (hc : Continuous G) (W : Clopens Tape) :
    IsLocallyConstant (report G W) := bit_lc (W.isClopen.preimage hc)

variable [Countable I] {g G : Mat I → Tape} {U : Set (Mat I)}

theorem local_balance (hg : Measurable g) (hd : Diffuse g) (hc : Continuous G)
    (ha : ∀ m ∉ U, G m = g m) (m : Mat I) (hm : m ∉ loud i U) :
    ∃ W : Clopens Tape, mean i (report G W) m ∈ Icc (1/4:ℝ) (3/4) := by
  let T := splice i m
  have ht : Continuous T := (splice_ct i).comp (continuous_const.prodMk continuous_id)
  let μ := (law I).map (g ∘ T)
  have hp : MeasurePreserving (g ∘ T) (law I) μ := ⟨hg.comp ht.measurable,rfl⟩
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map hp.measurable.aemeasurable
  letI : NoAtoms μ := ⟨fun x => (hp.measure_preimage
    (measurableSet_singleton x).nullMeasurableSet).symm.trans (hd i m x)⟩
  obtain ⟨W,hW⟩ := split_atomless μ
  refine ⟨W,?_⟩
  rw [← hp.measureReal_preimage W.isClopen.isOpen.measurableSet.nullMeasurableSet] at hW
  have h₁ : (law I).real (T ⁻¹' U) ≤ 1/8 := by
    have hl : law I (T ⁻¹' U) ≤ cost 3 := le_of_not_gt hm
    apply le_trans (ENNReal.toReal_mono (cost_ne_top 3) hl)
    norm_num [cost]
  have h₂ : |(law I).real ((G ∘ T) ⁻¹' (W : Set Tape)) -
      (law I).real ((g ∘ T) ⁻¹' (W : Set Tape))| ≤ 1/8 := by
    apply le_trans _ h₁
    exact compare_prob fun x hx => by simp only [mem_preimage,Function.comp_apply,ha (T x) hx]
  have he : mean i (report G W) m = (law I).real ((G ∘ T) ⁻¹' (W : Set Tape)) :=
    bit_int _ (P := fun w => G (T w) ∈ W)
      (W.isClopen.isOpen.measurableSet.preimage (hc.comp ht).measurable)
  rw [he]
  rw [abs_le] at hW h₂
  constructor <;> linarith

theorem balanced_selector (hg : Measurable g) (hd : Diffuse g) (hc : Continuous G)
    (hu : IsOpen U) (ha : ∀ m ∉ U, G m = g m) (i : I) :
    ∃ W : Mat I → Clopens Tape, IsLocallyConstant W ∧ Past i W ∧ ∀ m ∉ loud i U,
      mean i (report G (W m)) m ∈ Icc (1/4:ℝ) (3/4) := by
  let V := fun W : Clopens Tape =>
    loud i U ∪ (mean i (report G W)) ⁻¹' Icc (1/4:ℝ) (3/4)
  have ho : ∀ W, IsOpen (V W) := fun W =>
    (loud_open hu _).union (mean_lc i (report_lc hc W) _)
  have hall : ∀ m, ∃ W, m ∈ V W := by
    intro m
    by_cases hm : m ∈ loud i U
    · exact ⟨⊥,Or.inl hm⟩
    obtain ⟨W,hW⟩ := local_balance hg hd hc ha m hm
    exact ⟨W,Or.inr hW⟩
  obtain ⟨F,hf,hf'⟩ := choose_lc V ho hall
  let e := fun m : Mat I => splice i m (fun _ => false)
  have he : Continuous e := (splice_ct i).comp (continuous_id.prodMk continuous_const)
  refine ⟨F ∘ e,hf.comp_continuous he,fun m z h => congrArg F (splice_congr h _),?_⟩
  intro m hm
  have hh : pre i (e m) = pre i m := pre_splice _ _ _
  rcases hf' (e m) with h|h
  · apply (hm ?_).elim
    simp only [loud,splice,mem_setOf_eq,hh] at h
    exact h
  · rw [← mean_past i (report G ((F ∘ e) m)) hh]
    exact h

theorem probe_exists (hg : Measurable g) (hd : Diffuse g) (i : I) (n : ℕ) :
    ∃ P : Probe i, P.Accurate g n := by
  obtain ⟨G,hc,U,hu,hs,ha⟩ := tape_approx (μ := law I) hg (3+n)
  obtain ⟨W,hw,hp,hb⟩ := balanced_selector hg hd hc hu ha i
  let P : Probe i := {
    H := fun m z => report G (W m) z
    lc := lc_family (f := fun V : Clopens Tape => fun q : Mat I × Mat I => report G V q.2)
      (hw.comp_continuous continuous_fst) (fun V =>
        (report_lc hc V).comp_continuous continuous_snd)
    past := fun _ _ he => congrArg (report G) (hp he)
    binary := fun m z => by unfold report bitVal; split <;> simp }
  refine ⟨P,U ∪ loud i U,hu.measurableSet.union (loud_open hu i).measurableSet,?_,?_,?_⟩
  · rw [two_mul]
    exact (measure_union_le _ _).trans (add_le_add (hs.trans (cost_mono (by omega)))
      (loud_small hu.measurableSet i n hs))
  · intro m hm
    have he : P.p m = mean i (report G (W m)) m := by
      apply integral_congr_ae
      filter_upwards with w
      change report G (W (splice i m w)) (splice i m w) = _
      rw [hp (pre_splice i m w)]
    rw [he]
    exact hb m (fun h => hm (Or.inr h))
  · intro m hm z hz he
    change bitVal (G m ∈ W m) = bitVal (G z ∈ W m)
    rw [ha m (fun h => hm (Or.inl h)),ha z (fun h => hz (Or.inl h)),he]

#print axioms probe_exists

end Rows

end Martin
end
