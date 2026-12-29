import DncReconstruct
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

/-! Computing the probability of a clopen section when one of the
oracles is held fixed. Every probability comparison is strict. -/

def padBits (w : List Bool) : Tape := fun j => w.getD j false

def cutAtom (w : List Bool) (a : Atom) := select (a.1 % 2 = 0) (lit (a.1 / 2,a.2))
  (select (w.getD (a.1 / 2) false = a.2) truth [])

def portion (C u : Test) (w : List Bool) : Test :=
  both C (substitute u (cutAtom w))

theorem portion_eq {w : List Bool} {x : Tape} {C u : Test}
    (h : SameBelow (useOf u) (padBits w) x) :
    event (portion C u w) = event C ∩ {y | yes (given (join y x)) u} := by
  ext y
  have ht : ∀ a, yes (given y) (cutAtom w a) ↔
      given (join y (padBits w)) a.1 = some a.2 := by
    intro a
    by_cases ha : a.1 % 2 = 0
    · rw [cutAtom,select_pos ha,yes_lit]; simp [given,join,ha]
    · rw [cutAtom,select_neg ha,yes_select]; simp [given,join,padBits,ha]
  simp only [event,mem_setOf_eq,portion,yes_both,yes_rewrite ht,
    test_local (h.join_left y),mem_inter_iff]

variable {A : Type} [Primcodable A] {p : Cube} {L : ℕ} {B : Tape} {Φ : Numbering}

theorem query_bits {w : A → List Bool} {n : A → ℕ} (hw : Primrec w) (hn : Primrec n) :
    Query fun a x => SameBelow (n a) (padBits (w a)) x := by
  let t := fun d : A × ℕ => lit (d.2,(w d.1).getD d.2 false)
  have h : Query fun d x => yes (given x) (t d) :=
    ⟨t,by unfold t; fun_prop,fun _ _ => Iff.rfl⟩
  apply (Query.bAll hn h).iff
  intro a x
  simp [t,given,SameBelow,padBits,eq_comm]

theorem slice_search (hp : Majorant Φ B p) (L : ℕ) (C : Test)
    {u : A → Test} (hu : Primrec u) :
    ∃ t : A → Tape → Prop, Search t ∧ ∀ a x, Names p L x →
      (t a x ↔ (law p).real (event C) / 2 <
        (law p).real (event C ∩ {y | yes (given (join y x)) (u a)})) := by
  have pr : Primrec fun d : A × List Bool => portion C (u d.1) d.2 := by
    unfold portion cutAtom
    fun_prop
  obtain ⟨v,hv,he⟩ := recognizes_half (L := L) hp (Primrec.const C) pr
  have h := query_bits (w := fun d : A × List Bool => d.2) Primrec.snd
    (n := fun d => useOf (u d.1)) (by fun_prop)
  refine ⟨_,(h.search.and hv).ex,fun a x hx => ?_⟩
  constructor
  · rintro ⟨w,hw,hv'⟩
    have hb := (he (a,w) x hx).mp hv'
    dsimp only at hw hb
    rw [portion_eq hw] at hb
    exact hb
  · intro hh
    let w := (List.range (useOf (u a))).map x
    have hw : SameBelow (useOf (u a)) (padBits w) x := by
      intro j hj
      simp [padBits,w,List.getD_eq_getElem?_getD,List.getElem?_range hj]
    refine ⟨w,hw,(he (a,w) x hx).mpr ?_⟩
    dsimp only
    rwa [portion_eq hw]

/-! A majority clopen, without selecting a cylinder component. -/
theorem majority_clopen (p : Cube) {V : Set Tape} (hm : MeasurableSet V)
    (h : 0 < (law p).real V) :
    ∃ C : Test, (law p).real (event C)/2 < (law p).real (event C ∩ V) := by
  obtain ⟨W,hw,hd⟩ := clopen_error (μ := law p) hm (show 0 < (law p).real V/4 by positivity)
  obtain ⟨C,rfl⟩ := test_exists hw
  have h₁ : (law p).real (event C \ V) ≤ (law p).real V/4 := by
    apply le_trans _ hd
    exact measureReal_mono fun _ h' => Or.inr h'
  have h₂ : (law p).real (V \ event C) ≤ (law p).real V/4 := by
    apply le_trans _ hd
    exact measureReal_mono fun _ h' => Or.inl h'
  have a := measureReal_inter_add_diff (μ := law p) (s := event C) hm
  have b := measureReal_inter_add_diff (μ := law p) (s := V) hw.2.measurableSet
  rw [inter_comm] at b
  exact ⟨C,by linarith⟩

end FourDNC
end
