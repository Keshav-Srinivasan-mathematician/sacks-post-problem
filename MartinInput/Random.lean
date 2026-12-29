-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Split
import Mathlib.MeasureTheory.Measure.Prod

/-! # The random-join law on a cone

We first turn any almost surely correct local representative into one
that respects the equivalence relation everywhere. This uses a Borel
enumeration of the reals Turing reducible to a given tape. It does not
select one presentation per degree.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

theorem outside_countable {s : Set Tape} (hs : s.Countable) : ∃ x, x ∉ s := by
  by_contra! h
  haveI : Countable Tape := countable_univ_iff.mp (hs.mono (fun x _ => h x))
  obtain ⟨e,he⟩ := Countable.exists_injective_nat Tape
  let f := Function.extend e id (fun _ _ => false)
  let y := fun i => !(f i i)
  have hfy : f (e y) = y := he.extend_apply _ _ _
  have hh := congrFun hfy (e y)
  change f (e y) (e y) = !(f (e y) (e y)) at hh
  simp at hh

theorem countable_atoms (μ : Measure Tape) [SFinite μ] :
    {x | 0 < μ {x}}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (fun x => measurableSet_singleton x)
    (fun _ _ h => Set.disjoint_singleton.mpr h)

instance coin_noAtoms : NoAtoms coin where
  measure_singleton x := by
    obtain ⟨y,hy⟩ := outside_countable (countable_atoms coin)
    have h : coin {y} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hy)
    have he : {x} ⊆ plus (plus x y) ⁻¹' {y} := by
      intro z hz
      rw [show z = x from hz]
      change plus (plus x y) x = y
      funext n
      unfold plus
      cases x n <;> cases y n <;> rfl
    exact measure_mono_null he ((pmp_plus _).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet |>.trans h)

theorem ae_escape (x : Tape) : ∀ᵐ z ∂coin, ¬ degree z ≤ degree x := by
  simpa only [ae_iff,not_not] using (lower_countable x).measure_zero coin

theorem fill_meas (i : ℕ) : Measurable fun x : Tape => fill (machines i (given x)) := by
  apply measurable_pi_lambda
  intro n
  apply measurable_to_bool
  have e : {x : Tape | fill (machines i (given x)) n = true} =
      {x : Tape | machines i (given x) n = some true} := by
    ext x
    simp only [mem_setOf_eq,fill]
    cases machines i (given x) n <;> simp
  rw [show (fun x : Tape => fill (machines i (given x)) n) ⁻¹' {true} = _ from e]
  exact (positive_open (machines_eff i) (n,true)).measurableSet

def readTape (i : ℕ) (x : Tape) :=
  let v := fill (machines i (given x))
  if machines i (given x) = given v then v else x

theorem read_meas (i : ℕ) : Measurable (readTape i) :=
  Measurable.ite (Tags.correct_measurable measurable_id (fill_meas i) i) (fill_meas i) measurable_id

theorem read_le (i x) : degree (readTape i x) ≤ degree x := by
  simp only [readTape]
  split
  next h => exact le_iff.mpr ⟨_,machines_eff i,h⟩
  next => exact le_rfl

theorem read_iff {x y : Tape} : (∃ i, readTape i x = y) ↔ degree y ≤ degree x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact read_le _ _
  · intro h
    obtain ⟨i,hi⟩ := machines_exist (le_iff.mp h)
    refine ⟨i,?_⟩
    have he : fill (given y) = y := rfl
    simp [readTape,hi,he]

theorem measurable_exists_nat {X : Type*} [MeasurableSpace X] {p : X → ℕ → Prop}
    (hm : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∃ i, p x i} := by
  rw [show {x | ∃ i, p x i} = ⋃ i, {x | p x i} by ext; simp]
  exact MeasurableSet.iUnion hm

/-- Select the first qualifying value, with a fixed default when none qualifies. -/
theorem borel_pick {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (v : ℕ → X → Y) (hv : ∀ i, Measurable (v i)) (P : X → ℕ → Prop)
    (hm : ∀ i, MeasurableSet {x | P x i}) (y : Y) :
    ∃ f : X → Y, Measurable f ∧ ∀ x,
      (∃ i, P x i ∧ f x = v i x) ∨ ((¬ ∃ i, P x i) ∧ f x = y) := by
  let Q := fun i x => P x i ∨ ¬∃ j, P x j
  have hQ : ∀ i, MeasurableSet {x | Q i x} :=
    fun i => (hm i).union (measurable_exists_nat hm).compl
  have hn : ∀ x, ∃ i, Q i x := by
    intro x
    by_cases h : ∃ i, P x i
    · exact ⟨_,Or.inl h.choose_spec⟩
    · exact ⟨0,Or.inr h⟩
  let g := fun x => v (Nat.find (hn x)) x
  have hg : Measurable g := Measurable.find hv hQ hn
  refine ⟨fun x => if ∃ i, P x i then g x else y,
    Measurable.ite (measurable_exists_nat hm) hg measurable_const,?_⟩
  intro x
  dsimp only
  split
  next h => exact Or.inl ⟨_,(Nat.find_spec (hn x)).resolve_right (not_not.mpr h),rfl⟩
  next h => exact Or.inr ⟨h,rfl⟩

/-- A local Borel lift. The exceptional set is allowed to depend on the base. -/
def LocalLifts (F : Tape → TuringDegree) :=
  ∀ b, ∃ g : Tape → Tape, Measurable g ∧ ∀ᵐ z ∂coin, degree (g z) = F (weave b z)

theorem borel_lifts {f : Tape → Tape} (hm : Measurable f) : LocalLifts (Output f) :=
  fun b => ⟨_,hm.comp (weave_ct (continuous_const (y := b)) continuous_id).measurable,
    Eventually.of_forall fun _ => rfl⟩


/-- A version of a local lift whose output degrees are invariant even at
exceptional inputs. Membership in the saturation of the good set is tested
by a countable search through a Borel list. -/
theorem exact_lift {F : Tape → TuringDegree} (hi : Invariant F) (hl : LocalLifts F) (b) :
    ∃ f : Tape → Tape, Measurable f ∧ Invariant (Output f) ∧
      ∀ᵐ z ∂coin, degree (f (weave b z)) = F (weave b z) := by
  obtain ⟨g,hg,he⟩ := hl b
  obtain ⟨N,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let P := fun x i => readTape i x ∉ N ∧ degree (weave b (readTape i x)) = degree x
  have hp : ∀ i, MeasurableSet {x | P x i} := by
    intro i
    exact (hm.compl.preimage (read_meas i)).inter
      (eq_meas ((weave_ct (continuous_const (y := b)) continuous_id).measurable.comp
        (read_meas i)) measurable_id)
  have sat : ∀ ⦃x y⦄, degree x = degree y → (∃ i, P x i) → ∃ j, P y j := by
    rintro x y e ⟨i,hi⟩
    obtain ⟨j,hj⟩ := read_iff.mpr ((read_le i x).trans e.le)
    exact ⟨j,by unfold P; rw [hj,← e]; exact hi⟩
  obtain ⟨f,hf,h⟩ := borel_pick (fun i x => g (readTape i x))
    (fun i => hg.comp (read_meas i)) P hp (fun _ => false)
  have good : ∀ x, (∃ i, P x i) → degree (f x) = F x := by
    intro x hx
    rcases h x with ⟨i,⟨hN,hd⟩,e⟩|⟨h0,_⟩
    · rw [e,← hi hd]
      exact by_contra (fun hbad => hN (hs hbad))
    · exact (h0 hx).elim
  refine ⟨f,hf,?_,?_⟩
  · intro x y e
    by_cases hx : ∃ i, P x i
    · exact (good x hx).trans ((hi e).trans (good y (sat e hx)).symm)
    · have hy := mt (sat e.symm) hx
      have hx' := (h x).resolve_left (fun ⟨i,h,_⟩ => hx ⟨i,h⟩)
      have hy' := (h y).resolve_left (fun ⟨i,h,_⟩ => hy ⟨i,h⟩)
      exact congrArg degree (hx'.2.trans hy'.2.symm)
  · have hN : ∀ᵐ z ∂coin, z ∉ N := by simpa only [ae_iff,not_not] using hn
    filter_upwards [hN] with z hz
    apply good
    obtain ⟨i,hi⟩ := read_iff.mpr (right b z)
    exact ⟨i,by unfold P; rw [hi]; exact ⟨hz,rfl⟩⟩

theorem local_law {F : Tape → TuringDegree} (hi : Invariant F) (hl : LocalLifts F) (b) :
    (∃ d, ∀ᵐ z ∂coin, F (weave b z) = d) ∨ ∀ᵐ z ∂coin, degree b ≤ F (weave b z) := by
  obtain ⟨f,hf,hi',he⟩ := exact_lift hi hl b
  have hs := hf.comp (weave_ct (continuous_const (y := b)) continuous_id).measurable
  rcases (local_dichotomy (b := b) (f := f) hs (fun _ _ h => hi' h)).2 with ⟨c,h⟩|h
  · exact Or.inl ⟨degree c,(he.and h).mono fun _ ⟨h1,h2⟩ => h1.symm.trans h2⟩
  · exact Or.inr ((he.and h).mono fun _ ⟨h1,h2⟩ => h1 ▸ h2)


/-- Invariance under adjoining an independent fair real at this base. -/
def AtBase {α : Type*} (F : Tape → α) (x : Tape) :=
  ∀ᵐ z ∂coin, F (weave x z) = F x

def Stable {α : Type*} (F : Tape → α) := Cone (AtBase F)

theorem base_inv {α : Type*} {F : Tape → α} (hi : Invariant F) :
    Invariant (AtBase F) := by
  intro x y h
  unfold AtBase
  have e : (fun z => F (weave x z)) = (fun z => F (weave y z)) :=
    funext fun _ => hi (join_eq h rfl)
  have key : (fun z => F (weave x z) = F x) = (fun z => F (weave y z) = F y) := by
    funext z
    exact congrArg₂ Eq (congrFun e z) (hi h)
  exact congrArg (fun p : Tape → Prop => Filter.Eventually p (ae coin)) key

theorem assoc (x y z : Tape) :
    degree (weave x (weave y z)) = degree (weave (weave x y) z) :=
  le_antisymm (merge ((left x y).trans (left _ _))
    (merge ((right x y).trans (left _ _)) (right _ _)))
    (merge (merge (left _ _) ((left y z).trans (right _ _)))
      ((right y z).trans (right _ _)))

/-- The Fubini step requires no joint measurability of F. Null exceptional
sets can always be enlarged to measurable null sets before taking sections. -/
theorem stabilize_ae {α : Type*} {F : Tape → α} (hi : Invariant F) {b : Tape} {d : α}
    (h : ∀ᵐ z ∂coin, F (weave b z) = d) : ∀ᵐ z ∂coin, AtBase F (weave b z) := by
  have h2 : ∀ᵐ z ∂coin, ∀ᵐ w ∂coin, F (weave b (weave z w)) = d :=
    Measure.ae_ae_of_ae_prod (weave_pmp.quasiMeasurePreserving.ae h)
  filter_upwards [h,h2] with z hz hh
  filter_upwards [hh] with w hw
  exact (hi (assoc b z w)).symm.trans (hw.trans hz.symm)

theorem missing_stable {F : Tape → TuringDegree} (hi : Invariant F) (hl : LocalLifts F)
    (hm : ∃ a, Cone fun x => ¬ degree a ≤ F x)
    (hd : Cone (AtBase F) ∨ Cone fun x => ¬ AtBase F x) : Stable F := by
  apply cone_of_cofinal hd
  obtain ⟨a,ha⟩ := hm
  intro c
  obtain ⟨b,hb⟩ := ha
  let x := weave (weave b a) c
  have hb' : degree b ≤ degree x := (left b a).trans (left _ _)
  have ha' : degree a ≤ degree x := (right b a).trans (left _ _)
  rcases local_law hi hl x with ⟨d,h⟩|h
  · obtain ⟨z,hz⟩ := (stabilize_ae hi h).exists
    exact ⟨weave x z,(right _ _).trans (left _ _),hz⟩
  · obtain ⟨z,hz⟩ := h.exists
    exact (hb _ (hb'.trans (left x z)) (ha'.trans hz)).elim

theorem stable_not_dominates {F : Tape → TuringDegree} (hr : Realized F)
    (hs : Stable F) : ¬ Dominates F := by
  rintro ⟨b,hb⟩
  obtain ⟨x,hx,h⟩ := ((Cone.up b).and hs).exists
  obtain ⟨y,hy⟩ := hr x
  obtain ⟨z,hz,he⟩ := ((ae_escape y).and h).exists
  have hle := (right x z).trans (hb _ (hx.trans (left _ _)))
  rw [he,hy] at hle
  exact hz hle

theorem ae_meas {X : Type} [MeasurableSpace X] {P : X → Tape → Prop}
    (h : MeasurableSet {p : X × Tape | P p.1 p.2}) :
    MeasurableSet {x | ∀ᵐ z ∂coin, P x z} := by
  simp only [ae_iff]
  have h' := (measurable_measure_prodMk_left (ν := coin) h.compl)
    (measurableSet_singleton (0 : ℝ≥0∞))
  convert h' using 1


theorem base_meas {f : Tape → Tape} (hf : Measurable f) :
    MeasurableSet {x | AtBase (Output f) x} := by
  apply ae_meas
  exact eq_meas (hf.comp (weave_ct continuous_fst continuous_snd).measurable)
    (hf.comp measurable_fst)

theorem borel_stable_iff {f : Tape → Tape} (hm : Measurable f) (hi : Invariant (Output f)) :
    Stable (Output f) ↔ ¬ Dominates (Output f) :=
  ⟨stable_not_dominates (output_realized f),fun h =>
    missing_stable hi (borel_lifts hm) (borel_missing hm hi h)
      (borel_cone (base_inv hi) (base_meas hm))⟩

/-- The Borel half of the reduction is unconditional. -/
theorem borel_alternative {f : Tape → Tape} (hm : Measurable f) (hi : Invariant (Output f)) :
    Stable (Output f) ∨ Dominates (Output f) := by
  rw [borel_stable_iff hm hi]
  exact (em _).symm

#print axioms exact_lift
#print axioms borel_stable_iff


end Martin
end
