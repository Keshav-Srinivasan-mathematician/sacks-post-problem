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

/-! An n-c.e. set joined with the base has n-REA degree. Each
auxiliary set records disagreement with the limit after a specified
number of changes. The next set lets us enumerate the preceding one. -/

namespace Changes

variable {a A : Tape} {k : ℕ}

theorem next_iff (conv : ∀ j, ∀ᶠ t in atTop, a (Nat.pair j t) = A j) (k q : ℕ) :
    Disagreement a A k q = true ↔
      Flips a k (Nat.unpair q).1 (Nat.unpair q).2 ∧
      ∃ t, (Nat.unpair q).2 < t ∧ a q ≠ a (Nat.pair (Nat.unpair q).1 t) ∧
        Disagreement a A (k+1) (Nat.pair (Nat.unpair q).1 t) = false := by
  let j := (Nat.unpair q).1
  let s := (Nat.unpair q).2
  rw [Disagreement,flag_true]
  constructor
  · rintro ⟨h,hne⟩
    obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop s).and (conv j)).exists
    refine ⟨h,t,ht,?_,?_⟩
    · exact hne.trans_eq he.symm
    · rw [Bool.eq_false_iff,ne_eq,disagreement_pair]
      exact fun h => h.2 he
  · rintro ⟨h,t,ht,hne,hf⟩
    rw [Bool.eq_false_iff,ne_eq,disagreement_pair] at hf
    exact ⟨h,fun hh => hf ⟨⟨s,ht,h,by simpa only [s,Nat.pair_unpair] using hne⟩,hne.symm.trans_eq hh⟩⟩

theorem previous (conv : ∀ j, ∀ᶠ t in atTop, a (Nat.pair j t) = A j) (k : ℕ) :
    CEIn (join a (Disagreement a A (k+1))) (Disagreement a A k) := by
  let j := fun q : ℕ => (Nat.unpair q).1
  let s := fun q : ℕ => (Nat.unpair q).2
  let r := fun d : ℕ × ℕ => Nat.pair (j d.1) d.2
  have hj : Primrec j := by unfold j; fun_prop
  have hs : Primrec s := by unfold s; fun_prop
  have hr : Primrec r := by unfold r; fun_prop
  have h₁ := Tab.read (i := fun d : ℕ × ℕ => 2*d.1) (by fun_prop)
  have h₂ := Tab.read (i := fun d => 2*r d) (by fun_prop)
  have h₃ := Tab.read (i := fun d => 2*r d+1) (by fun_prop)
  have hne := ((h₁.pair h₂).query (r := fun v => v.1 = v.2) (by fun_prop)).not
  have hfalse := h₃.query (r := fun b => b = false) (by fun_prop)
  have hq := (Query.pure (Check.lt (hs.comp Primrec.fst) Primrec.snd)).and (hne.and hfalse)
  apply search_ce ((flips_query k hj hs).even.search.and hq.search.ex)
  intro q
  simp only [evens_join,join_even,join_odd,j,s,r]
  exact next_iff conv k q

theorem last_empty (conv : ∀ j, ∀ᶠ t in atTop, a (Nat.pair j t) = A j)
    (bound : ∀ j s, ¬ Flips a (k+1) j s) :
    Disagreement a A k = fun _ => false := by
  funext q
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨hf,t,ht,hne,_⟩ := (next_iff conv k q).mp h
  exact bound _ t ⟨(Nat.unpair q).2,ht,hf,by rwa [Nat.pair_unpair]⟩

theorem contains (h : ∀ j, a (Nat.pair j 0) = false) (A : Tape) :
    degree A ≤ degree (Disagreement a A 0) := by
  have e : A = Disagreement a A 0 ∘ (fun j => Nat.pair j 0) := by
    funext j
    cases he : A j <;> simp [Disagreement,Flips,h,he]
  have hr := reducible.reindex (Disagreement a A 0)
    (f := fun j => Nat.pair j 0) (by fun_prop)
  apply Oracle.le_iff.mpr
  rwa [← e] at hr

end Changes

open Changes

theorem nce_level {x A : Tape} {n : ℕ} (ha : NCE n x A) : Level n x (join x A) := by
  obtain ⟨a,hle,h₀,hconv,hbound⟩ := ha
  have build (r k : ℕ) (h : k+r = n) :
      ∃ z, Level r x z ∧ degree z ≤ degree (join x A) ∧ degree (Disagreement a A k) ≤ degree z := by
    induction r generalizing k with
    | zero =>
      rw [Nat.add_zero] at h
      subst k
      refine ⟨x,Level.zero _,below_join _ _,?_⟩
      rw [last_empty hconv hbound]
      exact tab_below (Tab.pure (Primrec.const false)) x
    | succ r ih =>
      obtain ⟨z,hz,hza,hd⟩ := ih (k+1) (by omega)
      have hce := (previous hconv k).up (join_le.mpr ⟨hle.trans hz.base,hd⟩)
      have he : degree (join a A) ≤ degree (join x A) :=
        join_le.mpr ⟨hle.trans (below_join _ _),second_le _ _⟩
      exact ⟨_,hz.step hce,join_le.mpr ⟨hza,(disagree_le a A k).trans he⟩,second_le _ _⟩
  obtain ⟨z,hz,hza,hd⟩ := build n 0 (by omega)
  exact hz.congr (le_antisymm (join_le.mpr ⟨hz.base,(contains h₀ _).trans hd⟩) hza)

theorem nce_finite_rea {x A z : Tape} {n : ℕ} (ha : NCE n x A)
    (h : degree z = degree (join x A)) : FiniteREA x z :=
  ((nce_level ha).congr h).finite

end FourDNC
end
