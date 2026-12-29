import DncCofinal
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

/-! Finite iterated relative enumerability. We use a list of listings,
newest first. A candidate for the tower can be checked to a specified
precision at a finite stage. Bounds on the use of positive witnesses
make it possible to transfer them between two different candidates. -/

namespace Tower

abbrev Stack := List Listing

def tip : Stack → Tape → Tape
  | [], x => x
  | u::us, x => join (tip us x) (u.answer (tip us x))

def base : Stack → Tape → Tape
  | [], z => z
  | _::us, z => base us (evens z)

@[simp] theorem base_tip (us : Stack) (x : Tape) : base us (tip us x) = x := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [base,tip,ih]

theorem base_le (us : Stack) (x : Tape) : degree x ≤ degree (tip us x) := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih => exact ih.trans (below_join _ _)

def Cut (U : Listing) (x : Tape) (s j : ℕ) :=
  ∃ r < s+1, useOf (U.tests (j,r)) ≤ s ∧ yes (given x) (U.tests (j,r))

variable {U : Listing} {s t m j : ℕ} {x y : Tape}

theorem Cut.transfer (h : Cut U x s j) (hst : s ≤ t) (hxy : SameBelow s x y) :
    Cut U y t j := by
  obtain ⟨r,hr,hu,hy⟩ := h
  exact ⟨r,by omega,hu.trans hst,(test_local (u := U.tests (j,r))
    (fun k hk => hxy k (hk.trans_le hu))).mp hy⟩

theorem cut_lim (U : Listing) (x : Tape) (j : ℕ) :
    ∀ᶠ t in atTop, U.answer x j = true ↔ Cut U x t j := by
  by_cases h : U.answer x j = true
  · obtain ⟨r,hr⟩ := (flag_true _).mp h
    filter_upwards [eventually_ge_atTop r,
      eventually_ge_atTop (useOf (U.tests (j,r)))] with t ht hu
    exact ⟨fun _ => ⟨r,by omega,hu,hr⟩,fun _ => h⟩
  · refine Eventually.of_forall (fun t => ⟨fun a => (h a).elim,?_⟩)
    rintro ⟨r,_,_,hr⟩
    exact (flag_true _).mpr ⟨r,hr⟩

def Valid : Stack → ℕ → ℕ → Tape → Prop
  | [], _, _, _ => True
  | u::us, m, t, z => Valid us m t (evens z) ∧
      ∀ j < m, (odds z j = true ↔ Cut u (evens z) t j)

theorem valid_lim (us : Stack) (x : Tape) (m : ℕ) :
    ∀ᶠ t in atTop, Valid us m t (tip us x) := by
  induction us with
  | nil => exact Eventually.of_forall fun _ => trivial
  | cons u us ih =>
    filter_upwards [ih,eventually_all.mpr (fun j : Fin m => cut_lim u (tip us x) j)]
      with t ht h
    simp only [tip,Valid,evens_join,odds_join]
    exact ⟨ht,fun j hj => h ⟨j,hj⟩⟩

theorem valid_lower {us : Stack} (h : Valid (U::us) m t x) :
    Valid us m t (evens x) := h.1

section Tests
variable {A : Type} [Primcodable A]

theorem cut_query (U : Listing) {s j : A → ℕ} (hs : Primrec s) (hj : Primrec j) :
    Query fun a x => Cut U x (s a) (j a) := by
  have ht : Primrec (fun d : A × ℕ => U.tests (j d.1,d.2)) :=
    U.pr.comp (by fun_prop)
  apply Query.bEx (f := fun a => s a + 1)
    (r := fun d x => useOf (U.tests (j d.1,d.2)) ≤ s d.1 ∧
      yes (given x) (U.tests (j d.1,d.2))) (by fun_prop)
  exact (Query.pure (Check.le (useOf_pr.comp ht) (hs.comp Primrec.fst))).and
    ⟨_,ht,fun _ _ => Iff.rfl⟩

theorem query_iff {P Q : A → Tape → Prop} (hP : Query P) (hQ : Query Q) :
    Query fun a x => (P a x ↔ Q a x) :=
  ((hP.and hQ).or (hP.not.and hQ.not)).iff (fun _ _ => by tauto)

theorem query_base {P : A → Tape → Prop} (us : Stack) (h : Query P) :
    Query fun a x => P a (base us x) := by
  induction us with
  | nil => exact h
  | cons u us ih => exact ih.even

theorem valid_query (us : Stack) {m t : A → ℕ} (hm : Primrec m) (ht : Primrec t) :
    Query fun a x => Valid us (m a) (t a) x := by
  induction us with
  | nil => exact Query.pure (Check.const True)
  | cons u us ih =>
    have q : Query fun d : A × ℕ => fun x => odds x d.2 = true := by
      exact (Tab.read (i := fun d : A × ℕ => 2*d.2+1)
        (by fun_prop)).query (r := fun b => b = true) (by fun_prop)
    exact ih.even.and (Query.bAll hm
      (query_iff q (cut_query u (ht.comp Primrec.fst) Primrec.snd).even))

end Tests

end Tower

def FiniteREA (x z : Tape) :=
  ∃ us : Tower.Stack, degree z = degree (Tower.tip us x)

end FourDNC
end
