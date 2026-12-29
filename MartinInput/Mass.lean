-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import SampleDegree
import Probe
import Density

/-! # Conditional probability of an open report

For each clopen restriction of the random tape, divide by its mass.
Null restrictions simply give zero. The discontinuity set of the
randomized name has measure zero at each parameter, so the probability
of a clopen test is continuous.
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

def share (H : Clopens Tape) (S : Set Tape) :=
  coin.real (S ∩ (H : Set Tape)) / coin.real (H : Set Tape)

theorem share_nonneg (H S) : 0 ≤ share H S :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem share_le (H S) : share H S ≤ 1 := by
  by_cases h : coin.real (H : Set Tape) = 0
  · simp [share,h]
  exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))).mpr
    (measureReal_mono inter_subset_right)

theorem share_add {S T : Set Tape} (H) (ht : MeasurableSet T) (hd : Disjoint S T) :
    share H S + share H T ≤ 1 := by
  refine le_trans ?_ (share_le H (S ∪ T))
  unfold share
  rw [union_inter_distrib_right,measureReal_union
    (hd.mono inter_subset_left inter_subset_left) (ht.inter H.isClopen.isOpen.measurableSet),
    add_div]

theorem share_mono (H) {S T} (h : S ⊆ T) : share H S ≤ share H T :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter h Subset.rfl))
    measureReal_nonneg

theorem share_large {S} (h : MeasurableSet S) (hp : coin S ≠ 0) {c : ℝ}
    (h0 : 0 < c) (h1 : c < 1) : ∃ H, c < share H S := by
  obtain ⟨n,_,x,hx⟩ := Cyl.big_cell h hp h0 h1 0
  refine ⟨⟨Cyl.cell n x,Cyl.cell_clopen _ _⟩,?_⟩
  have hc : 0 < coin.real (Cyl.cell n x) :=
    (mul_nonneg h0.le measureReal_nonneg).trans_lt
      (lt_of_lt_of_le hx (measureReal_mono inter_subset_right))
  exact (lt_div_iff₀ hc).mpr hx

theorem share_tendsto (H : Clopens Tape) {S : ℕ → Set Tape} (h : Monotone S) :
    Tendsto (fun n => share H (S n)) atTop (𝓝 (share H (⋃ n, S n))) := by
  unfold share
  rw [iUnion_inter]
  have hm : Monotone (fun n => S n ∩ (H : Set Tape)) :=
    fun _ _ h' => inter_subset_inter (h h') Subset.rfl
  exact ((ENNReal.tendsto_toReal (measure_ne_top coin _)).comp
    (tendsto_measure_iUnion_atTop hm)).div_const _

namespace Pack
variable {J X : Type} [Countable J] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] (C : Pack J)

abbrev Input (J X : Type) := (Tape × Box J) × X

def event (V : Set (Tape × X)) (q : Input J X) :=
  {r : Tape | (C.sample q.1.1 q.1.2 r, q.2) ∈ V}

def mass (H : Clopens Tape) (V : Set (Tape × X)) (q : Input J X) :=
  share H (C.event V q)

omit [TopologicalSpace X] [BorelSpace X] in
theorem event_meas {V : Set (Tape × X)} (hv : MeasurableSet V) (q : Input J X) :
    MeasurableSet (C.event V q) :=
  hv.preimage ((C.sample_meas measurable_const measurable_const measurable_id).prodMk
    measurable_const)

variable [SecondCountableTopology X]

theorem mass_ct (H : Clopens Tape) {V : Set (Tape × X)} (hv : IsClopen V) :
    Continuous (C.mass H V) := by
  let F := fun q : Input J X => fun r : Tape =>
    bitVal ((C.sample q.1.1 q.1.2 r,q.2) ∈ V)
  have hV := hv.isOpen.measurableSet
  have hF : ∀ q, Measurable (F q) := fun q =>
    Measurable.ite (C.event_meas hV q) measurable_const measurable_const
  let ρ := coin.restrict (H : Set Tape)
  have he : C.mass H V = fun q => (∫ r, F q r ∂ρ) / coin.real (H : Set Tape) := by
    ext q
    rw [bit_int ρ (C.event_meas hV q)]
    exact congrArg (fun a => a / coin.real (H : Set Tape))
      (measureReal_restrict_apply (μ := coin) (s := (H : Set Tape)) (C.event_meas hV q)).symm
  rw [he]
  apply Continuous.div_const
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) _ (integrable_const _)
  · apply ae_restrict_of_ae
    filter_upwards [clean_ae q.1.2] with r hr
    have hs : ContinuousAt (fun x : Input J X => C.sample x.1.1 x.1.2 r) q :=
      C.sample_ct (continuous_fst.comp continuous_fst).continuousAt
        (continuous_snd.comp continuous_fst).continuousAt continuousAt_const hr
    have hb : Continuous (fun z => bitVal (z ∈ V)) := (bit_lc hv).continuous
    exact hb.continuousAt.comp (hs.prodMk continuous_snd.continuousAt)
  · exact Eventually.of_forall fun x => Eventually.of_forall fun r => by
      unfold F bitVal
      split <;> simp

#print axioms mass_ct
omit [MeasurableSpace X] [BorelSpace X] [TopologicalSpace X] [SecondCountableTopology X] [Countable J] in
theorem mass_tendsto (H : Clopens Tape) {V : ℕ → Set (Tape × X)}
    (hv : Monotone V) (q : Input J X) :
    Tendsto (fun j => C.mass H (V j) q) atTop (𝓝 (C.mass H (⋃ j, V j) q)) := by
  have he : C.event (⋃ j, V j) q = ⋃ j, C.event (V j) q := by ext; simp [event]
  unfold mass
  rw [he]
  exact share_tendsto _ (fun _ _ hij _ h => hv hij h)

end Pack
end Estimates

end Martin
end
