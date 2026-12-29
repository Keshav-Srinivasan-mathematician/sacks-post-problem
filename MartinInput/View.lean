-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import OneGate
import Gates

/-! # Information available before each gate

Read the preceding signals on any extension of the available rows.
Where these signals are correct they are relatively continuous, so
the next open condition has an open extension to the ambient space.
The feasible current rows form a closed relation by compactness.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Gates
open Rows Least ML

variable {I : Type} [LinearOrder I]

abbrev Part (i : I) := Tape × Mat (Iio i)
abbrev View (i : I) := Signals (Part i × Tape)

def atRow (i : I) (q : Tape × Mat I) : Part i × Tape :=
  ((q.1,pre i q.2),row i q.2)

theorem atRow_ct (i : I) : Continuous (atRow i) :=
  (continuous_fst.prodMk ((pre_ct i).comp continuous_snd)).prodMk
    ((row_ct i).comp continuous_snd)

def fillPast (i : I) (a : Part i) : Tape × Mat I := (a.1,mix i a.2 (fun _ => false))

theorem fillPast_ct (i : I) : Continuous (fillPast i) :=
  continuous_fst.prodMk ((mix_ct i).comp (continuous_snd.prodMk continuous_const))

theorem fillPast_eq {i j : I} (h : j < i) (t m) :
    atRow j (fillPast i (t,pre i m)) = atRow j (t,m) := by
  have he : pre i (mix i (pre i m) (fun _ => false)) = pre i m := pre_mix _ _ _
  simp only [fillPast,atRow,pre_sub h.le he,pre_eq.mp he j h]

def Says {Y : Type} [TopologicalSpace Y] (s : Signals Y) (q : Y) (b : Bool) :=
  ∀ a, q ∈ s.say a ↔ b = a

def Ready (v : Tape → Cube I) (i : I) (S : ∀ j : Iio i, View j.val) : Set (Part i) :=
  {q | ∀ j, Says (S j) (atRow j.val (fillPast i q)) (v q.1 j)}

theorem prior_ct {v : Tape → Cube I} {i : I} (S : ∀ j : Iio i, View j.val) :
    Continuous (fun p : Ready v i S => prior v i p.val.1) := by
  refine continuous_pi fun j => ?_
  have h : ∀ b, IsOpen {p : Ready v i S | v p.val.1 j = b} := by
    intro b
    have hc := (atRow_ct j.val).comp ((fillPast_ct i).comp
      (continuous_subtype_val (p := fun q => q ∈ Ready v i S)))
    convert ((S j).open_say b).preimage hc using 1
    ext p
    exact (p.property j b).symm
  rw [continuous_bool_rng true]
  refine ⟨?_,h true⟩
  convert (h false).isClosed_compl using 1
  ext p
  simp [prior]

theorem current_open {v : Tape → Cube I} {i : I} (hi : OpenAt v i)
    (S : ∀ j : Iio i, View j.val) :
    ∃ E : Set (Part i), IsOpen E ∧ ∀ q ∈ Ready v i S, flag (q ∈ E) = v q.1 i := by
  obtain ⟨U,hu,hv⟩ := hi
  have h : IsOpen {p : Ready v i S | (p.val.1,prior v i p.val.1) ∈ U} :=
    hu.preimage (continuous_subtype_val.fst.prodMk (prior_ct S))
  obtain ⟨E,he,hE⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp h
  refine ⟨E,he,fun q hq => ?_⟩
  have hh : q ∈ E ↔ (q.1,prior v i q.1) ∈ U := Set.ext_iff.mp hE ⟨q,hq⟩
  exact Bool.eq_iff_iff.mpr (by simp only [flag,decide_eq_true_eq,hh,hv])

def feasible (K : Set (Tape × Mat I)) (i : I) :=
  {q : Part i × Tape | ∃ m : Mat I,
    (q.1.1,m) ∈ K ∧ pre i m = q.1.2 ∧ row i m = q.2}

theorem feasible_closed {K : Set (Tape × Mat I)} (hk : IsClosed K) (i : I) :
    IsClosed (feasible K i) := by
  apply closed_exists (S := {p : (Part i × Tape) × Mat I |
    (p.1.1.1,p.2) ∈ K ∧ pre i p.2 = p.1.1.2 ∧ row i p.2 = p.1.2})
  rw [setOf_and,setOf_and]
  exact (hk.preimage (continuous_fst.fst.fst.prodMk continuous_snd)).inter
    ((isClosed_eq ((pre_ct i).comp continuous_snd) continuous_fst.fst.snd).inter
      (isClosed_eq ((row_ct i).comp continuous_snd) continuous_fst.snd))

theorem feasible_min {K : Set (Tape × Mat I)} (i : I) {t m}
    (hm : Minimum {z | (t,z) ∈ K} m) :
    Minimum {w | ((t,pre i m),w) ∈ feasible K i} (row i m) := by
  refine ⟨⟨m,hm.1,rfl,rfl⟩,?_⟩
  rintro _ ⟨y,hy,he,rfl⟩ h
  exact hm.2 y hy (before_iff.mpr ⟨i,pre_eq.mp he,h⟩)

def Step (v : Tape → Cube I) (K : Set (Tape × Mat I)) (i : I) (d : ℕ)
    (old : ∀ j : Iio i, View j.val) (s : View i) :=
  (∀ a, coin {w | (a,w) ∈ s.err} ≤ cost d) ∧
  ∀ t m, Minimum {z | (t,z) ∈ K} m →
    (∀ j, Says (old j) (atRow j.val (t,m)) (v t j)) →
    atRow i (t,m) ∉ s.err → Says s (atRow i (t,m)) (v t i)

variable [Countable I]

theorem step_exists {v : Tape → Cube I} {i : I} (hi : OpenAt v i)
    {K : Set (Tape × Mat I)} (hk : IsClosed K) (d) (old : ∀ j : Iio i, View j.val) :
    ∃ s, Step v K i d old s := by
  obtain ⟨E,ho,he⟩ := current_open hi old
  obtain ⟨s,hs,ht⟩ := open_gate d (feasible_closed hk i) ho
  refine ⟨s,hs,fun t m hm hj herr => ?_⟩
  have hr : (t,pre i m) ∈ Ready v i old := by
    intro j
    rw [fillPast_eq j.property]
    exact hj j
  have h : flag ((t,pre i m) ∈ E) = v t i := he _ hr
  rw [← h]
  exact ht _ _ (feasible_min i hm) herr

#print axioms step_exists
end Gates

end Martin
end
