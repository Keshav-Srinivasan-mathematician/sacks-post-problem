import DncEstimate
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
open Nat.Partrec (Code)

/-! Bounded simulations for recovery of the odd track. The bound m
limits both the witness number and the oracle use. -/

variable {p : Cube} {f : Tape → Tape} {x y : Tape} {i j m n : ℕ} {b : Bool}

def SameBelow (m : ℕ) (x y : Tape) := ∀ j < m, x j = y j

theorem SameBelow.join_left (h : SameBelow m x y) (z : Tape) :
    SameBelow m (join z x) (join z y) := by
  intro i hi
  unfold join
  split
  · rfl
  · exact h _ (by omega)

theorem test_local {u : Test} (h : SameBelow (useOf u) x y) :
    yes (given x) u ↔ yes (given y) u := by
  unfold yes allYes
  apply exists_congr
  intro l
  apply and_congr_right
  intro hl
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  rw [given,given,h _ (lt_use hl ha)]

theorem hit_local {g : ℕ → Code} (h : SameBelow m x y) :
    yes (given x) (hit g i j m b) ↔ yes (given y) (hit g i j m b) := by
  rw [hit_iff,hit_iff]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hr
  exact test_local (fun k hk => h k (hk.trans_le hr))

theorem hit_mono {g : ℕ → Code} (h : m ≤ n)
    (h' : yes (given x) (hit g i j m b)) :
    yes (given x) (hit g i j n b) := by
  obtain ⟨r,hr,hu,hy⟩ := hit_iff.mp h'
  exact hit_iff.mpr ⟨r,hr.trans h,hu.trans h,hy⟩

theorem done_bits {g : ℕ → Code} :
    yes (given x) (done g i n m) ↔
      ∀ j < n, ∃ b, yes (given x) (hit g i j m b) := by
  simp only [done,yes_every,List.forall_mem_map,List.mem_range,yes_append,Bool.exists_bool]

theorem done_mono {g : ℕ → Code} {k : ℕ} (h : m ≤ k)
    (h' : yes (given x) (done g i n m)) :
    yes (given x) (done g i n k) := by
  refine done_bits.mpr fun j hj => ?_
  obtain ⟨b,hb⟩ := done_bits.mp h' j hj
  exact ⟨b,hit_mono h hb⟩

namespace Translator
variable (D : Translator p f)

theorem record_iff (i j : ℕ) (b : Bool) (y : Tape) :
    D.L i (given y) (2*j+1) = some b ↔
      ∃ r, yes (given y) (record D.codes i j b r) := by
  apply Iff.trans (D.code_ok i (2*j+1,b) (given y)).symm
  constructor
  · rintro ⟨s,t,h⟩
    refine ⟨Nat.pair s t,?_⟩
    simpa [record,raw] using h
  · rintro ⟨r,hr⟩
    exact ⟨(Nat.unpair r).1,(Nat.unpair r).2,hr⟩

theorem hit_correct (hx : x ∈ D.K) (hy : moveRow i x ∈ D.K)
    (h : yes (given (augmented f (moveRow i x))) (hit D.codes i j m b)) :
    f x j = b := by
  obtain ⟨r,_,_,hr⟩ := hit_iff.mp h
  have hk : moveRow i (moveRow i x) ∈ D.K := by rwa [move_invol]
  have e := (D.record_iff i j b _).mpr ⟨r,hr⟩
  rw [D.works _ _ hy hk,move_invol,given,augmented,join_odd] at e
  exact Option.some.inj e

set_option maxHeartbeats 500000 in
theorem done_eventually (n i : ℕ) (hx : x ∈ D.K) (hy : moveRow i x ∈ D.K) :
    ∀ᶠ m in atTop, yes (given (augmented f x)) (done D.codes i n m) := by
  have one : ∀ j : Fin n, ∀ᶠ m in atTop, ∃ b,
      yes (given (augmented f x)) (hit D.codes i j m b) := by
    intro j
    let b := f (moveRow i x) j
    have h : D.L i (given (augmented f x)) (2*j.val+1) = some b := by
      rw [D.works _ _ hx hy,given,augmented,join_odd]
    obtain ⟨r,hr⟩ := (D.record_iff i j.val b (augmented f x)).mp h
    filter_upwards [eventually_ge_atTop r,
      eventually_ge_atTop (useOf (record D.codes i j b r))] with m hm hm'
    exact ⟨b,hit_iff.mpr ⟨r,hm,hm',hr⟩⟩
  filter_upwards [eventually_all.mpr one] with m hm
  exact (done_bits (x := augmented f x) (i := i) (m := m) (n := n) (g := D.codes)).mpr (fun j hj => hm ⟨j,hj⟩)

end Translator

end FourDNC
end
