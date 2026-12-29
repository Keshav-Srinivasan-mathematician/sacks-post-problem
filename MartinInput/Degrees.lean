-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Local
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Turing cones and continuously parametrized reductions

Throughout, a tape is a binary sequence and `degree` is the mathlib Turing
degree of its characteristic function. The code for a continuous operation
is a single tape independent of the input. We also allow partial operations
continuous on an arbitrary domain.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

/-- A cone assertion about presentations. -/
def Cone (P : Tape → Prop) := ∃ b, ∀ x, degree b ≤ degree x → P x

def Cofinal (P : Tape → Prop) := ∀ b, ∃ x, degree b ≤ degree x ∧ P x

def Invariant {α : Sort*} (F : Tape → α) :=
  ∀ ⦃x y⦄, degree x = degree y → F x = F y

def Constant {α : Sort*} (F : Tape → α) := ∃ c, Cone fun x => F x = c

def Dominates (F : Tape → TuringDegree) := Cone fun x => degree x ≤ F x

def Preserves (F : Tape → TuringDegree) := ∀ a, Cone fun x => degree a ≤ F x

def PartI (F : Tape → TuringDegree) := Constant F ∨ Dominates F

variable {P Q : Tape → Prop} {x y z : Tape}

theorem left (x y) : degree x ≤ degree (weave x y) := le_iff.mpr (left_join x y)
theorem right (x y) : degree y ≤ degree (weave x y) := le_iff.mpr (right_join x y)
theorem merge (hx : degree x ≤ degree z) (hy : degree y ≤ degree z) :
    degree (weave x y) ≤ degree z := le_iff.mpr ((le_iff.mp hx).merge (le_iff.mp hy))

theorem merge_le {d : TuringDegree} (rep : ∃ z, d = degree z) (hx : degree x ≤ d)
    (hy : degree y ≤ d) : degree (weave x y) ≤ d := by
  obtain ⟨z,rfl⟩ := rep
  exact merge hx hy

theorem join_eq {u v : Tape} (hu : degree x = degree u) (hv : degree y = degree v) :
    degree (weave x y) = degree (weave u v) :=
  eq_iff.mpr ((eq_iff.mp hu).merge (eq_iff.mp hv))

theorem Cone.mono (h : Cone P) (f : ∀ x, P x → Q x) : Cone Q := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b, fun x hx => f x (hb x hx)⟩

theorem Cone.and (h : Cone P) (g : Cone Q) : Cone fun x => P x ∧ Q x := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := g
  exact ⟨weave b c, fun x hx => ⟨hb x ((left b c).trans hx), hc x ((right b c).trans hx)⟩⟩

theorem Cone.exists (h : Cone P) : ∃ x, P x := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,hb b le_rfl⟩

theorem Cone.up (b) : Cone fun x => degree b ≤ degree x := ⟨b, fun _ h => h⟩

theorem Cone.cofinal (h : Cone P) : Cofinal P := fun b => ((Cone.up b).and h).exists

theorem not_cone_iff : ¬ Cone P ↔ Cofinal (fun x => ¬ P x) := by
  simp [Cone,Cofinal,not_forall]

theorem countable_bound {I : Type*} [Countable I] (x : I → Tape) :
    ∃ z, ∀ i, degree (x i) ≤ degree z := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  let r : ℕ → Tape := Function.extend e x (fun _ _ => false)
  let z : Tape := fun n => r n.unpair.1 n.unpair.2
  refine ⟨z,fun i => le_iff.mpr ?_⟩
  have h := reducible.reindex z (f := fun n => Nat.pair (e i) n) (by fun_prop)
  simpa [Function.comp_def,z,r,he.extend_apply] using h

theorem cone_all {I : Type*} [Countable I] {P : I → Tape → Prop} (h : ∀ i, Cone (P i)) :
    Cone fun x => ∀ i, P i x := by
  choose b hb using h
  obtain ⟨c,hc⟩ := countable_bound b
  exact ⟨c,fun x hx i => hb i x ((hc i).trans hx)⟩

theorem le_meas {A : Type} [MeasurableSpace A] {f g : A → Tape}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | degree (f x) ≤ degree (g x)} := by
  have he : {x | degree (f x) ≤ degree (g x)} =
      ⋃ j, {x | machines j (given (g x)) = given (f x)} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,le_iff]
    exact ⟨machines_exist,fun ⟨j,hj⟩ => ⟨_,machines_eff j,hj⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => Tags.correct_measurable hg hf j

theorem eq_meas {A : Type} [MeasurableSpace A] {f g : A → Tape}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | degree (f x) = degree (g x)} := by
  simp only [eq_iff]
  exact LocalLaw.eqdeg_meas hf hg

/-- A real table of instructions. Each entry means that the finite
observations in the clause suffice for the indicated answer. -/
def tableCode (R : Atom × Clause → Prop) : Tape :=
  fun n => flag (R (parse (Atom × Clause) n))

theorem table_reduce (R : Atom × Clause → Prop) {u v : Tape}
    (h : ∀ n b, (∃ c, R ((n,b),c) ∧ allYes (given u) c) ↔ v n = b) :
    degree v ≤ degree (weave (tableCode R) u) := by
  let t := fun p : Atom × Clause =>
    both (lit (2 * Encodable.encode p,true))
      [p.2.map (fun a => (2*a.1+1,a.2))]
  have hp : Primrec t := by unfold t; fun_prop
  apply le_iff.mpr
  apply reduction_of_search (pos_test hp).ex
  intro n b
  rw [← h n b]
  apply exists_congr
  intro c
  rw [yes_both,yes_lit]
  simp only [given,tableCode,weave,join_even,Option.some.injEq,parse_enc,flag_true,
    yes,List.mem_singleton,exists_eq_left,allYes,List.forall_mem_map,join_odd]

/-- Relative continuity, with both input and output indexed by an arbitrary
space. Only the implication about finite observations is required. -/
theorem code_of_clauses {I : Type*} (f g : I → Tape)
    (h : ∀ x n, ∃ c, allYes (given (f x)) c ∧ ∀ y, allYes (given (f y)) c → g y n = g x n) :
    ∃ a, ∀ x, degree (g x) ≤ degree (weave a (f x)) := by
  let R := fun p : Atom × Clause => ∀ y, allYes (given (f y)) p.2 → g y p.1.1 = p.1.2
  refine ⟨tableCode R,fun x => table_reduce R ?_⟩
  intro n b
  constructor
  · exact fun ⟨_,hr,hc⟩ => hr x hc
  · rintro rfl
    obtain ⟨c,hc,h'⟩ := h x n
    exact ⟨c,h',hc⟩

theorem continuous_code {f : Tape → Tape} (hf : Continuous f) :
    ∃ a, ∀ x, degree (f x) ≤ degree (weave a x) := by
  apply code_of_clauses id f
  intro x n
  have hmem := ((isOpen_discrete {f x n}).preimage
    ((continuous_apply n).comp hf)).mem_nhds (x := x) (by simp)
  simp only [nhds_pi,Filter.mem_pi'] at hmem
  obtain ⟨s,U,hu,hsub⟩ := hmem
  refine ⟨s.toList.map (fun i => (i,x i)),?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rfl
  · intro y hy
    apply hsub (a := y)
    intro i hi
    have e : y i = x i :=
      Option.some.inj (hy _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩))
    rw [e]
    exact mem_of_mem_nhds (hu i)

theorem continuous_cone {f : Tape → Tape} (hf : Continuous f) :
    Cone (fun x => degree (f x) ≤ degree x) := by
  obtain ⟨a,ha⟩ := continuous_code hf
  exact ⟨a,fun x hx => (ha x).trans (merge hx le_rfl)⟩

theorem inverse_code {f : Tape → Tape} (hf : Continuous f) (hi : Function.Injective f) :
    ∃ a, ∀ x, degree x ≤ degree (weave a (f x)) :=
  code_of_clauses f id (Tables.compact_clause hf hi)

theorem lower_countable (x : Tape) : Set.Countable {y | degree y ≤ degree x} := by
  refine (countable_range (fun i => fill (machines i (given x)))).mono ?_
  intro y hy
  obtain ⟨i,hi⟩ := machines_exist (le_iff.mp hy)
  exact ⟨i,congrArg fill hi⟩

end Martin
end
