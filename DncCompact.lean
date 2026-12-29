import DncLevels
open MeasureTheory Set TopologicalSpace
open Filter hiding join
open SacksChecks SacksChecks.Effective SacksChecks.Effective.Oracle
open Encodable
open scoped Computability Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace FourDNC

/-! Effective compactness on Cantor space. Universal quantification
over a binary sequence preserves semidecidability for open tests. -/

namespace Basis

theorem continuous_right (x : Tape) : Continuous (fun z => join x z) := by
  apply continuous_pi
  intro i
  by_cases h : i % 2 = 0
  · simp only [join,h,if_true]; exact continuous_const
  · simp only [join,h,if_false]; exact continuous_apply _

theorem lock_local {x x' y : Tape} {m : ℕ} (h : SameBelow m x x') :
    SameBelow m (join x y) (join x' y) := by
  intro j hj
  unfold join
  split
  · exact h _ (by omega)
  · rfl

def lock (w : List Bool) (a : Atom) := select (a.1 % 2 = 0)
  (select (w.getD (a.1 / 2) false = a.2) truth []) (lit (a.1 / 2,a.2))

def full (u : Test) (w : List Bool) := same (substitute u (lock w)) truth

theorem full_iff {u : Test} {w : List Bool} {x : Tape}
    (h : SameBelow (useOf u) (padBits w) x) :
    full u w ↔ ∀ y, yes (given (join x y)) u := by
  have e (y : Tape) : yes (given y) (substitute u (lock w)) ↔ yes (given (join x y)) u := by
    apply Iff.trans _ (test_local (lock_local h))
    apply yes_rewrite
    intro a
    by_cases ha : a.1 % 2 = 0
    · rw [lock,select_pos ha,yes_select]; simp [given,join,padBits,ha]
    · rw [lock,select_neg ha,yes_lit]; simp [given,join,ha]
  simp only [full,same_iff,Set.ext_iff,event,mem_setOf_eq,e,yes_true,iff_true]

variable {A : Type} [Primcodable A] {P : A → Tape → Prop}

theorem search_open (hp : Search P) (a : A) : IsOpen {x | P a x} := by
  obtain ⟨u,_,he,_⟩ := search_stages hp
  have h : {x | P a x} = ⋃ t, event (u (a,t)) := by
    ext x; simp only [event,mem_iUnion,mem_setOf_eq,he]
  rw [h]
  exact isOpen_iUnion fun _ => (event_clopen _).2

theorem query_forall {u : A → Test} (hu : Primrec u) :
    Search fun a x => ∀ y, yes (given (join x y)) (u a) := by
  have hw := query_bits (w := @Prod.snd A (List Bool)) Primrec.snd
    (n := fun d => useOf (u d.1)) (by fun_prop)
  have hc : Check fun d : A × List Bool => full (u d.1) d.2 := by
    unfold full lock
    fun_prop
  apply (hw.and (Query.pure hc)).search.ex.iff
  intro a x
  constructor
  · rintro ⟨w,h,hf⟩
    exact (full_iff h).mp hf
  · intro h
    let w := (List.range (useOf (u a))).map x
    have he : SameBelow (useOf (u a)) (padBits w) x := by
      intro j hj
      simp [padBits,w,List.getD_eq_getElem?_getD,List.getElem?_range hj]
    exact ⟨w,he,(full_iff he).mpr h⟩

theorem search_forall (hp : Search P) : Search fun a x => ∀ y, P a (join x y) := by
  obtain ⟨u,hu,he,mono⟩ := search_stages hp
  apply (query_forall hu).ex.iff
  intro a x
  constructor
  · rintro ⟨s,h⟩ y
    exact (he _ _).mpr ⟨s,h y⟩
  · intro h
    let E := fun s => (fun y => join x y) ⁻¹' event (u (a,s))
    have hcov : univ ⊆ ⋃ s, E s := by
      intro y _
      exact mem_iUnion.mpr ((he a _).mp (h y))
    have hd : Directed (fun s t => s ⊆ t) E := by
      intro i j
      exact ⟨max i j,fun _ hi => mono _ _ _ _ (le_max_left _ _) hi,
        fun _ hj => mono _ _ _ _ (le_max_right _ _) hj⟩
    obtain ⟨s,hs⟩ := isCompact_univ.elim_directed_cover E
      (fun _ => (event_clopen _).2.preimage (continuous_right x)) hcov hd
    exact ⟨s,fun y => hs (mem_univ y)⟩

end Basis

end FourDNC
end
