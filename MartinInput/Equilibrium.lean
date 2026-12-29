-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Survey
import ProductFixed

/-! # Existence of consistent predictions

At each finite stage a continuous operator fills in a prediction from
the positive reports. Compactness keeps both the positive and the
negative constraints as the stages increase.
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

attribute [local instance] ctClopen

namespace Survey
variable (S : Survey X) (μ : Measure X) [IsProbabilityMeasure μ]

def total (i : Question) (a : Bool) (j : ℕ) (D : Clopens X) (z : State X) :=
  ∫ m in (D : Set X), S.test i a j z m ∂μ

theorem total_ct (i a j D) : Continuous (S.total μ i a j D) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun w => (S.score i a j w).meas.aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall (S.score i a j w).norm)
    (integrable_const _)
  exact Eventually.of_forall fun m =>
    ((S.test_ct i a j).comp (Continuous.prodMk_left m)).continuousAt

theorem total_mono (i a) {j k} (h : j ≤ k) (D z) :
    S.total μ i a j D z ≤ S.total μ i a k D z :=
  integral_mono ((S.score i a j z).int _) ((S.score i a k z).int _) (S.mono i a h z)

theorem total_both (i j D z) : S.total μ i true j D z + S.total μ i false j D z ≤
    μ.real (D : Set X) := by
  unfold total
  have h := (S.score i true j z).int (μ.restrict (D : Set X))
  have h' := (S.score i false j z).int (μ.restrict (D : Set X))
  rw [← integral_add h h']
  exact (integral_mono (h.add h') (integrable_const (1:ℝ)) (S.both i j z)).trans_eq
    (by simp [setIntegral_const])

def column (p : Param X) (i : Question) : Values X := fun D => p (i,D)

def stage (j : ℕ) : Set (State X) :=
  {z | ∀ i, column z.2 i ∈ body μ ∧ ∀ D : Clopens X,
    S.total μ i true j D z ≤ (z.2 (i,D)).val ∧
    (z.2 (i,D)).val + S.total μ i false j D z ≤ μ.real (D : Set X)}

theorem stage_closed (j) : IsClosed (S.stage μ j) := by
  rw [stage,setOf_forall]
  apply isClosed_iInter
  intro i
  rw [setOf_and,setOf_forall]
  refine ((body_closed μ).preimage
    (show Continuous (fun z : State X => column z.2 i) from
      continuous_pi fun D => (continuous_apply (i,D)).comp continuous_snd)).inter ?_
  apply isClosed_iInter
  intro D
  have hc : Continuous (fun z : State X => (z.2 (i,D)).val) :=
    continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)
  rw [setOf_and]
  exact (isClosed_le (S.total_ct μ _ _ _ _) hc).inter
    (isClosed_le (hc.add (S.total_ct μ _ _ _ _)) continuous_const)

theorem stage_le {j k} (h : j ≤ k) : S.stage μ k ⊆ S.stage μ j := by
  intro z hz i
  refine ⟨(hz i).1,fun D => ?_⟩
  obtain ⟨hl,hu⟩ := (hz i).2 D
  exact ⟨(S.total_mono μ _ _ h D z).trans hl,
    (add_le_add_left (S.total_mono μ _ _ h D z) _).trans hu⟩

theorem stage_exists (b : Tape) (j) : ∃ p, (b,p) ∈ S.stage μ j := by
  let F := fun p : Param X => fun t : Index X =>
    record μ _ (S.score t.1 true j (b,p)) t.2
  have hc : Continuous F := continuous_pi fun t =>
    ((S.total_ct μ t.1 true j t.2).comp (Continuous.prodMk_right b)).subtype_mk _
  obtain ⟨p,hp⟩ := fixed_product hc
  have he : ∀ i D, (p (i,D)).val = S.total μ i true j D (b,p) :=
    fun i D => congrArg Subtype.val (congrFun hp (i,D)).symm
  refine ⟨p,fun i => ⟨?_,fun D => ?_⟩⟩
  · have he' : column p i = record μ _ (S.score i true j (b,p)) :=
      funext fun D => (congrFun hp (i,D)).symm
    rw [he']
    exact record_mem _
  · rw [he i D]
    exact ⟨le_rfl,S.total_both _ _ _ _ _⟩

def solutions : Set (State X) := ⋂ j, S.stage μ j

theorem closed : IsClosed (S.solutions μ) := isClosed_iInter (S.stage_closed μ)

theorem has_solution (b) : ∃ p, (b,p) ∈ S.solutions μ := by
  let F := fun j => Prod.mk b ⁻¹' S.stage μ j
  have hc : ∀ j, IsClosed (F j) :=
    fun j => (S.stage_closed μ j).preimage (Continuous.prodMk_right b)
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun i _ h => S.stage_le μ (Nat.le_succ i) h)
    (fun i => S.stage_exists μ b i) (hc 0).isCompact hc
  exact ⟨p,mem_iInter.mpr fun j => mem_iInter.mp hp j⟩

#print axioms has_solution
/-- Confidence in a specified answer, given a prediction for true. -/
def agree (a : Bool) (v : ℝ) : ℝ := if a then v else 1 - v

theorem forecasts {z : State X} (hz : z ∈ S.solutions μ) (i : Question) :
    ∃ e : X → ℝ, Score e ∧
      (∀ D : Clopens X, (∫ m in (D : Set X), e m ∂μ) = (z.2 (i,D)).val) ∧
      ∀ᵐ m ∂μ, ∀ a, (z,m) ∈ S.high i a → 7/8 < agree a (e m) := by
  have h : ∀ j, z ∈ S.stage μ j := mem_iInter.mp hz
  obtain ⟨e,he,hv⟩ := realize ((h 0 i).1)
  have hl : ∀ j, S.test i true j z ≤ᵐ[μ] e := by
    intro j
    apply score_order (S.score _ _ _ _) he
    intro D
    rw [hv D]
    exact ((h j i).2 D).1
  have hu : ∀ j, S.test i false j z ≤ᵐ[μ] fun m => 1 - e m := by
    intro j
    apply score_order (S.score _ _ _ _) he.compl
    intro D
    rw [integral_sub (integrable_const _) (he.int _),hv D,setIntegral_const,smul_eq_mul,mul_one]
    exact le_sub_iff_add_le'.mpr ((h j i).2 D).2
  refine ⟨e,he,hv,?_⟩
  have hl' : ∀ᵐ m ∂μ, ∀ j, S.test i true j z m ≤ e m := ae_all_iff.mpr hl
  have hu' : ∀ᵐ m ∂μ, ∀ j, S.test i false j z m ≤ 1 - e m := ae_all_iff.mpr hu
  filter_upwards [hl',hu'] with m h₁ h₂
  rintro a ⟨j,hj⟩
  cases a
  · exact hj.trans_le (h₂ j)
  · exact hj.trans_le (h₁ j)

#print axioms forecasts

end Survey
end Estimates

end Martin
end
