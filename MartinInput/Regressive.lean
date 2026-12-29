-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Sparse

/-! # Pointed parametrization and regressive outputs

A cofinal set on which one fixed oracle machine returns a label yields
a continuous labelling on a cone. For stable countable fields, sparse
coding rules this out as soon as the field eventually avoids each label.
This argument works without any claim that an arbitrary Borel function is
continuous on a cone.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

/-- Countable completeness of the dual ideal, without invariance. -/
theorem cofinal_index {I : Type*} [Countable I] {P : I → Tape → Prop}
    (h : Cofinal fun x => ∃ i, P i x) : ∃ i, Cofinal (P i) := by
  by_contra! hc
  have h' : ∀ i, Cone (fun x => ¬ P i x) := by
    intro i
    by_contra hn
    have hx := not_cone_iff.mp hn
    simp only [not_not] at hx
    exact hc i hx
  obtain ⟨b,hb⟩ := cone_all h'
  obtain ⟨x,hx,i,hi⟩ := h b
  exact hb x hx i hi

def PointGame (P : Tape → Prop) (x y : Tape) := ¬ (degree x ≤ degree y ∧ P y)

/-- A continuous map into the cofinal set, equivalent to its input
on a cone. Injectivity is unnecessary. -/
theorem point_map {P : Tape → Prop} (hc : Cofinal P) (hd : Decided (PointGame P)) :
    ∃ g : Tape → Tape, Continuous g ∧ (∀ x, P (g x)) ∧
      (∀ x, degree x ≤ degree (g x)) ∧ Cone fun x => degree x = degree (g x) := by
  rcases hd with ⟨f,hf,hw⟩|⟨g,hg,hw⟩
  · obtain ⟨b,hb⟩ := continuous_cone hf.continuous
    obtain ⟨y,hy,h⟩ := hc b
    exact (hw y ⟨hb y hy,h⟩).elim
  · have h : ∀ x, degree x ≤ degree (g x) ∧ P (g x) := fun x => not_not.mp (hw x)
    exact ⟨g,hg.continuous,fun x => (h x).2,fun x => (h x).1,
      (continuous_cone hg.continuous).mono fun x hx => le_antisymm (h x).1 hx⟩

theorem point_decided {P : Tape → Prop} (hm : MeasurableSet {x | P x}) :
    Decided (PointGame P) := by
  apply Games.measurable
  exact ((le_meas measurable_fst measurable_snd).inter (hm.preimage measurable_snd)).compl

theorem borel_point {P : Tape → Prop} (hm : MeasurableSet {x | P x}) (hc : Cofinal P) :
    ∃ g : Tape → Tape, Continuous g ∧ (∀ x, P (g x)) ∧
      (∀ x, degree x ≤ degree (g x)) ∧ Cone fun x => degree x = degree (g x) :=
  point_map hc (point_decided hm)

theorem exists_atom {Y : Type*} {g : Tape → Y} {D : Set Y} (hc : D.Countable)
    (hg : ∀ᵐ r ∂coin, g r ∈ D) : ∃ y ∈ D, coin {r | g r = y} ≠ 0 := by
  by_contra! h
  have hz : ∀ᵐ r ∂coin, ∀ y ∈ D, g r ≠ y := by
    apply (ae_ball_iff hc).mpr
    intro y hy
    simpa only [ae_iff,ne_eq,not_not] using h y hy
  obtain ⟨r,hr,h'⟩ := (hg.and hz).exists
  exact h' _ hr rfl

abbrev Field := Tape → Set Tape

def Small (A : Field) := ∀ x, (A x).Countable

def Avoids (A : Field) := ∀ y, Cone fun x => y ∉ A x

def BorelField (A : Field) := MeasurableSet {p : Tape × Tape | p.2 ∈ A p.1}

theorem avoids_countable {A : Field} (ha : Avoids A) {D : Set Tape} (hd : D.Countable) :
    Cone fun x => ∀ y ∈ D, y ∉ A x := by
  letI := hd.to_subtype
  exact (cone_all (fun y : D => ha y)).mono fun x hx y hy => hx ⟨y,hy⟩

/-- This is where the two ingredients, stability and continuous coding,
are used together. -/
theorem no_continuous_label {A : Field} (hi : Invariant A) (hs : Stable A)
    (hc : Small A) (ha : Avoids A) {g : Tape → Tape} (hg : Continuous g) :
    ¬ Cone fun x => g x ∈ A x := by
  obtain ⟨R,D,hd,hD⟩ := Sparse.sparse_coding hg
  rintro ⟨b,hb⟩
  obtain ⟨x,hx,hst,hdeg,hav⟩ :=
    ((Cone.up b).and (hs.and (R.encode_degree.and (avoids_countable ha hd)))).exists
  have h : ∀ᵐ r ∂coin, g (R.encode x r) ∈ A x := by
    filter_upwards [hst] with r hr
    have hle := hx.trans ((left x r).trans (R.recover x r))
    rw [← hr,← hi (hdeg r)]
    exact hb _ hle
  obtain ⟨y,hy,hy'⟩ := exists_atom (hc x) h
  exact hav y (hD x y hy') hy

def Offers (A : Field) (i : ℕ) (x : Tape) :=
  machines i (given x) = given (fill (machines i (given x))) ∧
    fill (machines i (given x)) ∈ A x

theorem offers_meas {A : Field} (hm : BorelField A) (i : ℕ) :
    MeasurableSet {x | Offers A i x} :=
  (Tags.correct_measurable measurable_id (fill_meas i) i).inter
    (hm.preimage (measurable_id.prodMk (fill_meas i)))

theorem offers_iff {A : Field} {x : Tape} :
    (∃ i, Offers A i x) ↔ ∃ y ∈ A x, degree y ≤ degree x := by
  constructor
  · rintro ⟨i,he,h⟩
    exact ⟨_,h,le_iff.mpr ⟨_,machines_eff i,he⟩⟩
  · rintro ⟨y,h,hy⟩
    obtain ⟨i,hi⟩ := machines_exist (le_iff.mp hy)
    exact ⟨i,by unfold Offers; rw [hi]; exact ⟨rfl,h⟩⟩

theorem total_continuous {X : Type} [TopologicalSpace X] {v : X → Tape} (hv : Continuous v)
    {i : ℕ} {f : X → Tape} (ht : ∀ x, machines i (given (v x)) = given (f x)) :
    Continuous f := by
  apply continuous_pi
  intro n
  apply continuous_discrete_rng.mpr
  intro b
  have he : (fun x => f x n) ⁻¹' {b} = v ⁻¹' {z | machines i (given z) n = some b} := by
    ext x
    simp [ht,given]
  rw [he]
  exact (positive_open (machines_eff i) (n,b)).preimage hv

theorem no_computable_label {A : Field} (hi : Invariant A) (hs : Stable A)
    (hc : Small A) (ha : Avoids A) (hd : ∀ i, Decided (PointGame (Offers A i))) :
    Cone fun x => ∀ y ∈ A x, ¬degree y ≤ degree x := by
  by_contra hn
  have h := not_cone_iff.mp hn
  push_neg at h
  have h' : Cofinal fun x => ∃ i, Offers A i x := by
    intro b
    obtain ⟨x,hx,hy⟩ := h b
    exact ⟨x,hx,offers_iff.mpr hy⟩
  obtain ⟨i,hi'⟩ := cofinal_index (P := Offers A) h'
  obtain ⟨v,hv,ho,_,he⟩ := point_map hi' (hd i)
  have ht := total_continuous hv (i := i)
    (f := fun x => fill (machines i (given (v x)))) (fun x => (ho x).1)
  apply no_continuous_label hi hs hc ha ht
  exact he.mono fun x hx => (hi hx).symm ▸ (ho x).2

theorem borel_no_computable_label {A : Field} (hi : Invariant A) (hs : Stable A)
    (hc : Small A) (ha : Avoids A) (hm : BorelField A) :
    Cone fun x => ∀ y ∈ A x, ¬degree y ≤ degree x :=
  no_computable_label hi hs hc ha fun i => point_decided (offers_meas hm i)

def Reps (F : Tape → TuringDegree) : Field := fun x => {y | degree y = F x}

theorem reps_inv {F : Tape → TuringDegree} (hi : Invariant F) : Invariant (Reps F) := by
  intro x y h
  unfold Reps
  rw [hi h]

theorem reps_stable {F : Tape → TuringDegree} (hs : Stable F) : Stable (Reps F) := by
  apply hs.mono
  intro x h
  filter_upwards [h] with z hz
  unfold Reps
  rw [hz]

theorem reps_small {F : Tape → TuringDegree} (hr : Realized F) : Small (Reps F) := by
  intro x
  obtain ⟨y,hy⟩ := hr x
  exact (lower_countable y).mono fun z hz => le_of_eq ((show degree z = F x from hz).trans hy)

theorem reps_borel {f : Tape → Tape} (hm : Measurable f) : BorelField (Reps (Output f)) :=
  eq_meas measurable_snd (hm.comp measurable_fst)

def FiberDecisions (F : Tape → TuringDegree) :=
  ∀ y, (Cone fun x => F x = degree y) ∨ Cone (fun x => F x ≠ degree y)

theorem borel_fibers {f : Tape → Tape} (hm : Measurable f)
    (hi : Invariant (Output f)) : FiberDecisions (Output f) :=
  fun _ => borel_cone (fun _ _ h => by rw [hi h]) (eq_meas hm measurable_const)

theorem reps_avoid {F : Tape → TuringDegree} (hd : FiberDecisions F)
    (hn : ¬ Constant F) : Avoids (Reps F) :=
  fun y => ((hd y).resolve_left (fun h => hn ⟨_,h⟩)).mono fun _ h => Ne.symm h

theorem stable_excludes_regression {F : Tape → TuringDegree} (hi : Invariant F)
    (hr : Realized F) (hs : Stable F) (ha : Avoids (Reps F))
    (hd : ∀ i, Decided (PointGame (Offers (Reps F) i))) :
    Cone fun x => ¬F x ≤ degree x := by
  apply (no_computable_label (reps_inv hi) (reps_stable hs) (reps_small hr) ha hd).mono
  intro x hx
  obtain ⟨y,hy⟩ := hr x
  rw [hy]
  exact hx y hy.symm

theorem borel_incomparable {f : Tape → Tape} (hm : Measurable f)
    (hi : Invariant (Output f)) (h : ¬ PartI (Output f)) :
    Cone fun x => (¬degree (f x) ≤ degree x) ∧ ¬degree x ≤ degree (f x) := by
  obtain ⟨hn,hd⟩ := not_or.mp h
  have h₁ := stable_excludes_regression hi (output_realized f) ((borel_stable_iff hm hi).mpr hd)
    (reps_avoid (borel_fibers hm hi) hn) (fun i => point_decided (offers_meas (reps_borel hm) i))
  have h₂ := borel_cone (P := fun x => degree x ≤ Output f x)
    (fun _ _ e => by dsimp only; rw [hi e,e]) (le_meas measurable_id hm)
  exact h₁.and (h₂.resolve_left hd)

/-- Part I for cofinally regressive Borel invariant maps, in its stronger
form that the constant alternative is necessary. -/
theorem borel_regressive {f : Tape → Tape} (hm : Measurable f)
    (hi : Invariant (Output f)) (h : Cofinal (fun x => degree (f x) < degree x)) :
    Constant (Output f) := by
  have hd : ¬Dominates (Output f) := by
    rintro ⟨b,hb⟩
    obtain ⟨x,hx,hl⟩ := h b
    exact hl.not_ge (hb x hx)
  by_contra hc
  obtain ⟨b,hb⟩ := borel_incomparable hm hi (not_or.mpr ⟨hc,hd⟩)
  obtain ⟨x,hx,hl⟩ := h b
  exact (hb x hx).1 hl.le

theorem borel_comparable {f : Tape → Tape} (hm : Measurable f)
    (hi : Invariant (Output f))
    (h : Cofinal (fun x => degree (f x) ≤ degree x ∨ degree x ≤ degree (f x))) :
    PartI (Output f) := by
  by_contra hn
  obtain ⟨b,hb⟩ := borel_incomparable hm hi hn
  obtain ⟨x,hx,hl⟩ := h b
  exact (not_or.mpr (hb x hx)) hl

theorem borel_continuous {f : Tape → Tape} (hm : Continuous f)
    (hi : Invariant (Output f)) : PartI (Output f) :=
  borel_comparable hm.measurable hi ((continuous_cone hm).mono fun _ h => Or.inl h).cofinal

#print axioms Sparse.sparse_coding
#print axioms borel_no_computable_label
#print axioms borel_regressive
#print axioms borel_comparable


end Martin
end
