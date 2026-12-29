-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import LexMin

/-! # Random minima as countably many marks

A mark is the least element of a nonempty closed class whose open
complement has a code below the input, and must itself be random over
the input. Different presentations of an input give the same set of
marks. The first bit of a minimum on an empty class is never used.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

open Least OpenCodes ML

variable {I : Type} [Countable I] [LinearOrder I]

def Mark (x : Tape) (m : Cube I) :=
  Good (fair I) x m ∧ ∃ c, degree c ≤ degree x ∧ Minimum (closed c) m

namespace Mark

theorem inv {x y : Tape} (h : degree x = degree y) (m : Cube I) : Mark x m ↔ Mark y m := by
  rw [Mark,Mark,ML.inv (fair I) h,h]

/-- Any one fixed compact-section construction yields marks on a cone
provided its minima are random. -/
theorem of_family {K : Set (Tape × Cube I)} (hk : IsClosed K) :
    Cone fun v => ∀ x, degree x ≤ degree v → ∀ m,
      Good (fair I) v m → Minimum {z | (x,z) ∈ K} m → Mark v m := by
  apply (high_closed_sections hk).mono
  intro v hv x hx m hm h
  obtain ⟨c,hc,he⟩ := hv x hx
  exact ⟨hm,c,hc,he.symm ▸ h⟩

theorem lift {x y : Tape} {m : Cube I} (hx : Mark x m) (he : degree x ≤ degree y)
    (hy : Good (fair I) y m) : Mark y m := by
  obtain ⟨c,hc,hm⟩ := hx.2
  exact ⟨hy,c,hc.trans he,hm⟩

variable [WellFoundedLT I]

def core (I : Type) [Countable I] (x : Tape) : Set (Cube I) :=
  {m | (x,m) ∉ universal (fair I) 1}

omit [LinearOrder I] [WellFoundedLT I] in
theorem core_closed : IsClosed {p : Tape × Cube I | p.2 ∈ core I p.1} :=
  (universal_open _ _).isClosed_compl

omit [LinearOrder I] [WellFoundedLT I] in
theorem core_nonempty (x) : (core I x).Nonempty := by
  by_contra! h
  have hu : (univ : Set (Cube I)) ⊆ {m | (x,m) ∈ universal (fair I) 1} := by
    intro m _
    by_contra hn
    exact (notMem_empty m) (h ▸ (show m ∈ core I x from hn))
  have ht := (measure_mono hu).trans (universal_bound (fair I) 1 x)
  rw [measure_univ] at ht
  exact not_lt.mpr ht (cost_lt 0)

omit [LinearOrder I] [WellFoundedLT I] in
theorem core_compact (x) : IsCompact (core I x) :=
  (core_closed.preimage (show Continuous (fun m : Cube I => (x,m))
    from continuous_const.prodMk continuous_id)).isCompact

def seed (I : Type) [Countable I] [LinearOrder I] [WellFoundedLT I] (x : Tape) :=
  pick (core I x)

theorem seed_min (x) : Minimum (core I x) (seed I x) :=
  minimum (core_compact x) (core_nonempty x)

theorem seed_good (x) : Good (fair I) x (seed I x) := good_of_miss (seed_min x).1

theorem seed_mark : Cone fun x => Mark x (seed I x) :=
  (of_family core_closed).mono fun x hx => hx x le_rfl _ (seed_good x) (seed_min x)

def source (I : Type) [Countable I] (i : ℕ) (x : Tape) : Set (Cube I) :=
  (active (machines i (given x)))ᶜ

omit [LinearOrder I] [WellFoundedLT I] in
theorem source_closed (i) : IsClosed {p : Tape × Cube I | p.2 ∈ source I i p.1} :=
  (joint_machine _).isClosed_compl

omit [LinearOrder I] [WellFoundedLT I] in
theorem source_compact (i x) : IsCompact (source I i x) :=
  ((source_closed i).preimage (show Continuous (fun m : Cube I => (x,m))
    from continuous_const.prodMk continuous_id)).isCompact

def item (I : Type) [Countable I] [LinearOrder I] [WellFoundedLT I] (i : ℕ) (x : Tape) :=
  pick (source I i x)

def Valid (I : Type) [Countable I] [LinearOrder I] [WellFoundedLT I] (i : ℕ) (x : Tape) :=
  machines i (given x) = given (fill (machines i (given x))) ∧
  item I i x ∈ source I i x ∧ Good (fair I) x (item I i x)

theorem item_meas (i) : Measurable (item I i) := pick_meas (source_closed i)

theorem valid_meas (i) : MeasurableSet {x | Valid I i x} :=
  (Tags.correct_measurable measurable_id (fill_meas i) i).inter
    (((source_closed i).measurableSet.preimage (measurable_id.prodMk (item_meas i))).inter
    ((good_meas (fair I)).preimage (measurable_id.prodMk (item_meas i))))

theorem valid_min {i x} (h : Valid I i x) : Minimum (source I i x) (item I i x) :=
  minimum (source_compact _ _) ⟨_,h.2.1⟩

theorem valid_mark {i x} (h : Valid I i x) : Mark x (item I i x) := by
  refine ⟨h.2.2,_,le_iff.mpr ⟨_,machines_eff i,h.1⟩,?_⟩
  have he : closed (fill (machines i (given x))) = source I i x := by
    unfold source closed opened
    exact congrArg (fun z => (active z)ᶜ) h.1.symm
  rw [he]
  exact valid_min h

theorem index_of {x : Tape} {m : Cube I} (h : Mark x m) :
    ∃ i, Valid I i x ∧ item I i x = m := by
  obtain ⟨hm,c,hc,hmin⟩ := h
  obtain ⟨i,hi⟩ := machines_exist (le_iff.mp hc)
  have he : source I i x = closed c := by rw [source,hi]; rfl
  have hf : item I i x = m := by
    rw [item,he]
    exact (eq_pick (isClosed_closed _).isCompact hmin).symm
  exact ⟨i,by rw [Valid,hf,he,hi]; exact ⟨rfl,hmin.1,hm⟩,hf⟩

theorem countable (x) : {m : Cube I | Mark x m}.Countable :=
  (countable_range fun i => item I i x).mono
    (fun m hm => by obtain ⟨i,_,e⟩ := index_of hm; exact ⟨i,e⟩)

#print axioms seed_mark
#print axioms valid_meas
end Mark


end Martin
end
