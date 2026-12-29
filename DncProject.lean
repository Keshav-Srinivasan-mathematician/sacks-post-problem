import DncRoute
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

/-! Enumerating candidate chains using just the bottom oracle. -/

namespace Tower

variable {A : Type} [Primcodable A] {P : A → Tape → Prop}

theorem skip_pr (n : ℕ) : Primrec (skip n) := by
  induction n with
  | zero => exact Primrec.id
  | succ n ih => exact ih.comp Primrec.list_tail

theorem route_search (us : Stack) (J : Listing) (k : ℕ)
    {w : A → Word} {b t : A → ℕ} (hw : Primrec w) (hb : Primrec b) (ht : Primrec t) :
    Search fun a z => Route us J k (w a) (b a) (t a) z := by
  induction k generalizing A with
  | zero =>
    simp only [Route]
    exact ((Query.pure (Check.le hb ht)).and (valid_query us hb ht)).search
  | succ k ih =>
    let f := fun d : A × (ℕ × ℕ) => d.1
    let s := fun d : A × (ℕ × ℕ) => d.2.1
    let r := fun d : A × (ℕ × ℕ) => d.2.2
    have hf : Primrec f := Primrec.fst
    have hs : Primrec s := Primrec.fst.comp Primrec.snd
    have hr : Primrec r := Primrec.snd.comp Primrec.snd
    have hg := atD_pr (hw.comp hf) (Primrec.const 0)
    have hq := (Query.pure (Check.le (hb.comp hf) hs)).and
      ((valid_query us (hb.comp hf) hs).and
        ((query_base us (query_snapshot J hg hs (Primrec.const false))).and
          (query_base us (query_snapshot J hg hr (Primrec.const true)))))
    have hx := ih (Primrec.list_tail.comp (hw.comp hf)) hr (ht.comp hf)
    apply (hq.search.and hx).ex.iff
    intro a z
    simp only [Route,f,r,s,Prod.exists,and_assoc]

/-- The odd component of a finite test can be supplied by a finite
string, with an arbitrary tail. -/
theorem plug_iff (u : Test) (x : Tape) (w : List Bool) :
    yes (given x) (substitute u (cutAtom w)) ↔ yes (given (join x (padBits w))) u := by
  apply yes_rewrite
  intro a
  by_cases h : a.1 % 2 = 0
  · rw [cutAtom,select_pos h,yes_lit]; simp [given,join,h]
  · rw [cutAtom,select_neg h,yes_select]; simp [given,join,h,padBits]

theorem search_project (hp : Search P) : Search fun a x => ∃ y, P a (join x y) := by
  obtain ⟨u,hu,he,_⟩ := search_stages hp
  let t := fun d : A × (ℕ × List Bool) => substitute (u (d.1,d.2.1)) (cutAtom d.2.2)
  have hq : Query fun d x => yes (given x) (t d) := ⟨t,by unfold t cutAtom; fun_prop,fun _ _ => Iff.rfl⟩
  apply hq.search.ex.iff
  intro a x
  constructor
  · rintro ⟨⟨s,w⟩,hs⟩
    exact ⟨padBits w,(he _ _).mpr ⟨s,(plug_iff _ _ _).mp hs⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨s,hs⟩ := (he _ _).mp hy
    let w := (List.range (useOf (u (a,s)))).map y
    have hw : SameBelow (useOf (u (a,s))) (padBits w) y := by
      intro j hj
      simp [padBits,w,List.getD_eq_getElem?_getD,List.getElem?_range hj]
    exact ⟨(s,w),(plug_iff _ _ _).mpr ((test_local (hw.join_left x)).mpr hs)⟩

theorem search_bottom (us : Stack) (hp : Search P) :
    Search fun a x => ∃ z, base us z = x ∧ P a z := by
  induction us generalizing P with
  | nil =>
    exact hp.iff (fun _ _ => by simp [base])
  | cons u us ih =>
    apply (ih (search_project hp)).iff
    intro a x
    constructor
    · rintro ⟨y,he,w,hw⟩
      exact ⟨join y w,by rwa [base,evens_join],hw⟩
    · rintro ⟨z,he,hz⟩
      exact ⟨evens z,he,odds z,by rwa [show join (evens z) (odds z) = z from join_split z]⟩

end Tower

end FourDNC
end
