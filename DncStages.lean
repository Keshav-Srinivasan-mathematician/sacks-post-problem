import DncTheoremA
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

/-! Relative enumerations and finite stabilization. -/

/-- A is c.e. relative to x in the intrinsic domain formulation. -/
def CEIn (x A : Tape) := ∃ q : ℕ →. ℕ, q ≤ᵀ oracle x ∧ A = domain q

theorem ce_index (e : ℕ) : CE (Oracle.W e) :=
  ((in_list (Oracle.W e)).mpr ⟨e,rfl⟩).ce

theorem ce_in_iff {x A : Tape} : CEIn x A ↔ ∃ j, A = Oracle.W j x := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨j,hj⟩ := domain_index hq
    exact ⟨j,hj.symm⟩
  · rintro ⟨j,rfl⟩
    exact index_domain x j

theorem CEIn.list {x A : Tape} (h : CEIn x A) : ∃ U : Listing, U.answer x = A := by
  obtain ⟨j,rfl⟩ := ce_in_iff.mp h
  obtain ⟨U,hU⟩ := (ce_index j).list
  exact ⟨U,congrFun hU x⟩

theorem ce_in {f : Tape → Tape} (h : CE f) (x : Tape) : CEIn x (f x) := by
  obtain ⟨e,rfl⟩ := (in_list f).mp ((ce_iff_program f).mp h)
  exact index_domain x e

theorem CEIn.le_jump {x A : Tape} (h : CEIn x A) : degree A ≤ degree (jump x) := by
  obtain ⟨q,hq,rfl⟩ := h
  exact domain_complete hq

def snapshot (U : Listing) (x : Tape) (t : ℕ) : Tape :=
  fun j => flag (yes (given x) (U.stageTest j t))

theorem enter (U : Listing) (x : Tape) (j : ℕ) :
    U.answer x j = true ↔ ∃ t, snapshot U x t j = true := by
  simp only [snapshot,flag_true,U.answer_iff]

theorem settled (U : Listing) (x : Tape) (k : ℕ) :
    ∀ᶠ t in atTop, SameBelow k (snapshot U x t) (U.answer x) := by
  have h : ∀ j : Fin k, ∀ᶠ t in atTop, snapshot U x t j = U.answer x j := by
    intro j
    cases hj : U.answer x j with
    | false =>
      refine Eventually.of_forall fun t => Bool.eq_false_iff.mpr fun h => ?_
      exact Bool.false_ne_true (hj.symm.trans ((enter _ _ _).mpr ⟨t,h⟩))
    | true =>
      obtain ⟨s,hs⟩ := (U.answer_iff _ _).mp hj
      filter_upwards [eventually_ge_atTop s] with t ht
      exact (flag_true _).mpr (U.rises _ _ ht hs)
  filter_upwards [eventually_all.mpr h] with t ht
  exact fun j hj => ht ⟨j,hj⟩

theorem remains {U : Listing} {x : Tape} {k s t : ℕ} (hst : s ≤ t)
    (h : SameBelow k (snapshot U x s) (U.answer x)) :
    SameBelow k (snapshot U x t) (U.answer x) := by
  intro j hj
  cases he : U.answer x j with
  | false => exact Bool.eq_false_iff.mpr fun h' =>
      Bool.false_ne_true (he.symm.trans ((enter _ _ _).mpr ⟨t,h'⟩))
  | true => exact (flag_true _).mpr (U.rises _ _ hst ((flag_true _).mp ((h j hj).trans he)))

theorem agree_iff (U : Listing) (x A : Tape) (k t : ℕ) :
    yes (given (join x A)) (U.agreeTest k t) ↔ SameBelow k (snapshot U x t) A := by
  simp only [Listing.agreeTest,yes_every,List.forall_mem_map,List.mem_range,yes_append,
    yes_both,total_negative,position,yes_lit,even_yes,evens_join,SameBelow]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  cases he : A j <;> simp [given,join_odd,he,snapshot]

theorem snapshot_iff (U : Listing) (x : Tape) (s : ℕ) (u : Test) :
    yes (given x) (substitute u (U.guess s)) ↔ yes (given (join x (snapshot U x s))) u :=
  yes_rewrite (fun a => U.guess_iff s a x)

variable {A : Type} [Primcodable A]

theorem query_snapshot (U : Listing) {n t : A → ℕ} {b : A → Bool}
    (hn : Primrec n) (ht : Primrec t) (hb : Primrec b) :
    Query fun a x => snapshot U x (t a) (n a) = b a := by
  have q : Query fun a x => yes (given x) (U.stageTest (n a) (t a)) :=
    ⟨_,U.stageTest_pr hn ht,fun _ _ => Iff.rfl⟩
  exact (q.tab.pair (Tab.pure hb)).query (r := fun v => v.1 = v.2) (by fun_prop)

theorem search_snapshot (U : Listing) {P : A → Tape → Prop} (hP : Search P) {t : A → ℕ}
    (ht : Primrec t) : Search fun a x => P a (join x (snapshot U x (t a))) := by
  obtain ⟨u,hu,he,_⟩ := search_stages hP
  let v := fun d : A × ℕ => substitute (u d) (U.guess (t d.1))
  have h : Query fun d x => yes (given x) (v d) :=
    ⟨v,by unfold v; fun_prop,fun _ _ => Iff.rfl⟩
  apply h.search.ex.iff
  intro a x
  simp only [v,snapshot_iff,← he]

end FourDNC
end
