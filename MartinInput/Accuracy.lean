-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Blend

/-! # Two finite tests on possible next markers

The first compares the mean prediction on a randomized choice with
the current one. The second compares finitely many rounded tapes and
selects a common finite length detecting all their differences, up
to a prescribed exceptional set.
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
namespace Mixture
open Estimates Estimates.Survey Cyl
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]


def Close (F : Forecast μ) (w : ℕ → Tape) (u : Tape) (T : Lot) (l : ℕ) (δ : ℝ) (m : X) :=
  ∀ n < l, |pay F w T n m - F.e u n m| ≤ δ

theorem close_choice (F : Forecast μ) {w : ℕ → Tape} {u} (hw : Tendsto w atTop (𝓝 u))
    (l : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T, μ.real {m | ¬ Close F w u T l δ m} ≤ ε := by
  let a := ε / ((l:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨T,hT⟩ := small_blend F hw l (show 0 < δ^2 * a by positivity)
  let D := fun n => {m | δ < |pay F w T n m - F.e u n m|}
  have hd : ∀ n < l, μ.real (D n) ≤ a := by
    intro n hn
    let g := pay F w T n
    let p := F.e u n
    let f := fun m => (g m - p m) * (g m - p m)
    have hnn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun m => mul_self_nonneg _
    have hs : D n ⊆ {m | δ^2 ≤ f m} := by
      intro m hm
      have h : δ < |g m - p m| := hm
      exact (pow_le_pow_left₀ hδ.le h.le 2).trans_eq
        ((sq_abs _).trans (sq _))
    have hb := mul_meas_ge_le_integral_of_nonneg hnn
      (cross_int (pay_score F w T n) (pay_score F w T n) (F.score u n)) (δ^2)
    exact (measureReal_mono hs).trans
      (le_of_mul_le_mul_left (hb.trans (hT n hn)) (by positivity))
  refine ⟨T,(measureReal_mono (s₂ := ⋃ n ∈ Finset.range l, D n) ?_).trans ?_⟩
  · intro m hm
    simp only [mem_setOf_eq,Close,not_forall,not_le] at hm
    obtain ⟨n,hn,h⟩ := hm
    exact mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr hn,h⟩
  · refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum (fun i hi => hd i (Finset.mem_range.mp hi))).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    calc
      _ ≤ ((l:ℝ)+1) * a := mul_le_mul_of_nonneg_right (by linarith) ha.le
      _ = ε := by unfold a; field_simp

def rounded (F : Forecast μ) (w : Tape) (m : X) : Tape :=
  fun n => flag (1/2 < F.e w n m)

theorem rounded_meas (F : Forecast μ) (w) : Measurable (rounded F w) := by
  apply measurable_pi_lambda
  intro n
  apply measurable_to_bool
  simp only [rounded,flag,preimage,mem_singleton_iff,decide_eq_true_eq]
  exact measurableSet_lt measurable_const (F.score w n).meas

theorem rounded_eq {F : Forecast μ} {w n m b} (h : 1/2 < agree b (F.e w n m)) :
    rounded F w m n = b := by
  cases b
  · simp only [agree,Bool.false_eq_true,if_false] at h
    exact decide_eq_false (by linarith : ¬1/2 < F.e w n m)
  · exact decide_eq_true h

def Separate (F : Forecast μ) (A : Finset Tape) (l : ℕ) (m : X) :=
  ∀ u ∈ A, ∀ v ∈ A, (∀ i < l, rounded F u m i = rounded F v m i) →
    rounded F u m = rounded F v m

theorem separate_choice (F : Forecast μ) (A : Finset Tape) (k) {ε : ℝ} (hε : 0 < ε) :
    ∃ l ≥ k, μ.real {m | ¬Separate F A l m} ≤ ε := by
  let B := fun l => {m | ¬Separate F A l m}
  have hb : ∀ l, MeasurableSet (B l) := by
    intro l
    apply MeasurableSet.compl (s := {m | Separate F A l m})
    simp only [Separate,setOf_forall]
    apply MeasurableSet.biInter (A.countable_toSet)
    intro u _
    apply MeasurableSet.biInter (A.countable_toSet)
    intro v _
    let P := {m | ∀ i < l, rounded F u m i = rounded F v m i}
    let Q := {m | rounded F u m = rounded F v m}
    have hh : {m | (∀ i < l, rounded F u m i = rounded F v m i) →
        rounded F u m = rounded F v m} = Pᶜ ∪ Q := by
      ext; simp only [P,Q,mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]
    rw [hh]
    unfold P
    simp only [setOf_forall]
    refine MeasurableSet.union (MeasurableSet.compl ?_) ?_
    · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        isClosed_diagonal.measurableSet.preimage
          (((measurable_pi_apply n).comp (rounded_meas F u)).prodMk
           ((measurable_pi_apply n).comp (rounded_meas F v)))
    · exact isClosed_diagonal.measurableSet.preimage ((rounded_meas F u).prodMk (rounded_meas F v))
  have hm : Antitone B := by
    intro a b hab m h hs
    exact h fun u hu v hv e => hs u hu v hv fun i hi => e i (hi.trans_le hab)
  have he : ⋂ l, B l = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m h
    have ht : ∀ᶠ l in atTop, Separate F A l m := by
      apply (eventually_all_finset A).mpr
      intro u _
      apply (eventually_all_finset A).mpr
      intro v _
      by_cases e : rounded F u m = rounded F v m
      · exact Eventually.of_forall fun _ _ => e
      obtain ⟨n,hn⟩ := not_forall.mp (mt funext e)
      exact (eventually_gt_atTop n).mono fun l hl he => (hn (he n hl)).elim
    obtain ⟨l,hl⟩ := ht.exists
    exact mem_iInter.mp h l hl
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hb i).nullMeasurableSet) hm
      ⟨0,measure_ne_top μ _⟩)
  rw [he,measure_empty,ENNReal.toReal_zero] at ht
  exact ((eventually_ge_atTop k).and (ht.eventually_le_const hε)).exists

#print axioms close_choice
#print axioms separate_choice
end Mixture

end Martin
end
