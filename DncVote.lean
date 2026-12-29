import DncSelection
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

/-! Interleave voting rounds. Voting on individual bits rather than
whole output prefixes suffices, since all wrong votes are charged to
the same set of bad endpoints for the entire round. -/

open Effective.Coordinates (address)
open scoped Classical

abbrev Round := Atom × ℕ × Plan
def sizeOfRound (a : Round) := width a.2.1

namespace Translator
variable {p : Cube} {f : Tape → Tape} (D : Translator p f)

def ballot (a : Round × ℕ) (x : Tape) : Prop :=
  let y := moveRow a.2 x
  let z := a.1.2.2
  yes (given (join y (predict z.2 y))) (hit D.codes a.2 a.1.1.1 z.1 a.1.1.2)

theorem ballot_query : Query D.ballot := by
  have := D.pr
  let u := fun a : Round × ℕ =>
    address.swapped a.2 (substitute (hit D.codes a.2 a.1.1.1 a.1.2.2.1 a.1.1.2)
      (askTable a.1.2.2.2))
  refine ⟨u,by unfold u; fun_prop,fun a x => ?_⟩
  unfold u
  rw [address.swapped_iff,simulate_iff]
  rfl

def votes (a : Round) (x : Tape) := voters sizeOfRound D.ballot a x

theorem vote_mem {a : Round} {i : Fin (sizeOfRound a)} {x : Tape} :
    i ∈ D.votes a x ↔ D.ballot (a,i.val) x := by
  simp only [votes,voters,Finset.mem_filter,Finset.mem_univ,true_and]

def majority (a : Round) (x : Tape) :=
  (1/2:ℝ) * sizeOfRound a < (D.votes a x).card

theorem majority_search : Search D.majority := by
  have h := D.ballot_query.search.quorum (m := sizeOfRound)
    (by unfold sizeOfRound; fun_prop) 1 2 (by decide)
  simpa only [Nat.cast_one,Nat.cast_ofNat] using h

def danger (Z : ℕ → Plan) (n : ℕ) :=
  D.Kᶜ ∪ (joint f (checkTable (Z n).1 (Z n).2))ᶜ

def wins (Z : ℕ → Plan) (n : ℕ) (i : Fin (width n)) :=
  moveRow i.val ⁻¹' joint f (D.exam n i.val (Z n))

set_option maxHeartbeats 600000 in
theorem sound_vote {Z : ℕ → Plan} {n j : ℕ} {b : Bool} {x : Tape} {i : Fin (width n)}
    (hx : x ∈ D.K) (hi : i ∉ hits (sample (width n)) (D.danger Z n) x)
    (h : i ∈ D.votes ((j,b),n,Z n) x) : f x j = b := by
  have hg := mt hit_mem.mpr hi
  simp only [danger,mem_union,not_or,mem_compl_iff,not_not] at hg
  have he := (checks.mp hg.2).join_left (moveRow i.val x)
  have hv := D.vote_mem.mp h
  change yes (given (join (moveRow i.val x) (predict (Z n).2 (moveRow i.val x))))
    (hit D.codes i.val j (Z n).1 b) at hv
  have ht := (hit_local (g := D.codes) (i := i.val) (j := j) (b := b) he).mp hv
  exact D.hit_correct (i := i.val) (m := (Z n).1) hx hg.1 ht

theorem success_vote {Z : ℕ → Plan} {n j : ℕ} {x : Tape} {i : Fin (width n)}
    (hx : x ∈ D.K) (hj : j < n+1) (hi : i ∉ hits (sample (width n)) (D.danger Z n) x)
    (h : i ∈ successes (D.wins Z n) x) :
    i ∈ D.votes ((j,f x j),n,Z n) x := by
  have hg := mt hit_mem.mpr hi
  simp only [danger,mem_union,not_or,mem_compl_iff,not_not] at hg
  have hy : moveRow i.val x ∈ joint f (D.exam n i.val (Z n)) := (Finset.mem_filter.mp h).2
  obtain ⟨ht,hd⟩ := D.pass_iff.mp hy
  obtain ⟨b,hb⟩ := done_bits.mp hd j hj
  have he := (checks.mp ht).join_left (moveRow i.val x)
  rw [D.hit_correct hx hg.1 hb]
  exact D.vote_mem.mpr ((hit_local he).mpr hb)

theorem no_wrong {Z : ℕ → Plan} {n j : ℕ} {b : Bool} {x : Tape}
    (hx : x ∈ D.K)
    (hr : 16*(hits (sample (width n)) (D.danger Z n) x).card < width n)
    (hv : D.majority ((j,b),n,Z n) x) : f x j = b := by
  by_contra h
  have sub : D.votes ((j,b),n,Z n) x ⊆ hits (sample (width n)) (D.danger Z n) x :=
    fun i hi => Classical.byContradiction (fun hh => h (D.sound_vote hx hh hi))
  have h₁ : (2:ℝ) * (D.votes ((j,b),n,Z n) x).card < width n := by
    exact_mod_cast (show 2 * (D.votes ((j,b),n,Z n) x).card < width n by
      have := Finset.card_le_card sub; omega)
  change (1/2:ℝ) * width n < (D.votes ((j,b),n,Z n) x).card at hv
  linarith

theorem enough {Z : ℕ → Plan} {n j : ℕ} {x : Tape}
    (hx : x ∈ D.K) (hj : j ≤ n)
    (hr : 16*(hits (sample (width n)) (D.danger Z n) x).card < width n)
    (hc : x ∈ covered (D.wins Z n)) :
    D.majority ((j,f x j),n,Z n) x := by
  have sub : successes (D.wins Z n) x ⊆ D.votes ((j,f x j),n,Z n) x ∪
      hits (sample (width n)) (D.danger Z n) x := by
    intro i hi
    by_cases he : i ∈ hits (sample (width n)) (D.danger Z n) x
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (D.success_vote hx (Nat.lt_succ_of_le hj) he hi)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change 3*width n < 4*(successes (D.wins Z n) x).card at hc
  have hh : (width n:ℝ) < 2*(D.votes ((j,f x j),n,Z n) x).card := by
    exact_mod_cast (show width n < 2*(D.votes ((j,f x j),n,Z n) x).card by omega)
  change (1/2:ℝ) * width n < (D.votes ((j,f x j),n,Z n) x).card
  linarith

theorem recover {Z : ℕ → Plan} {v : ℕ × Plan → Tape → Prop} {H x : Tape}
    (hv : Search v) (hz : ∀ n z, v (n,z) H ↔ z = Z n)
    (hx : x ∈ D.K)
    (hr : ∀ n, 16*(hits (sample (width n)) (D.danger Z n) x).card < width n)
    (hw : ∀ j, ∃ n ≥ j, x ∈ covered (D.wins Z n)) :
    degree (f x) ≤ degree (join H x) := by
  have h := ((Query.pure (r := fun a : Round => a.1.1 ≤ a.2.1) (by fun_prop)).search.and
    ((search_evens (hv.pre Primrec.snd)).and (search_odds D.majority_search))).ex
  apply Oracle.le_iff.mpr
  apply h.reduces
  intro j b
  simp only [evens_join,odds_join]
  constructor
  · rintro ⟨⟨n,z⟩,_,he,hm⟩
    obtain rfl := (hz n z).mp he
    exact D.no_wrong hx (hr n) hm
  · rintro rfl
    obtain ⟨n,hn,hc⟩ := hw j
    exact ⟨(n,Z n),hn,(hz _ _).mpr rfl,D.enough hx hn (hr n) hc⟩

end Translator

end FourDNC
end
