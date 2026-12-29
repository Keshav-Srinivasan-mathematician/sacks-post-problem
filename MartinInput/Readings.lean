-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Exclusion

/-! # Consequences for fixed Borel lists -/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Rows
variable {I : Type} [Countable I] [LinearOrder I] [WellFoundedLT I] {F : Tape → TuringDegree}

theorem avoid_list (hi : Invariant F) (hr : Realized F) (hs : Stable F) (ha : Avoids (Reps F))
    (hg : MarkGames (Reps F)) {L : ℕ → Mat I → Tape} (hl : ∀ n, Measurable (L n)) :
    Cone fun x => ∀ m : Mat I, Mark x m → ∀ n, F x ≠ degree (L n m) := by
  have h : Safe I (Reps F) := safe (reps_inv hi) (reps_stable hs) (reps_small hr) ha hg
  exact (cone_all fun n => h (L n) (hl n)).mono
    (fun _ hx m hm n he => hx n m hm he.symm)

theorem borel_list {f : Tape → Tape} (hf : Measurable f) (hi : Invariant (Output f))
    {L : ℕ → Mat I → Tape} (hl : ∀ n, Measurable (L n))
    (h : Cofinal fun x => ∃ m : Mat I, Mark x m ∧ ∃ n, degree (f x) = degree (L n m)) :
    PartI (Output f) := by
  by_contra hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  obtain ⟨b,hb⟩ := avoid_list hi (output_realized f) ((borel_stable_iff hf hi).mpr h₂)
    (reps_avoid (borel_fibers hf hi) h₁) (borel_games (reps_borel hf)) hl
  obtain ⟨x,hx,m,hm,n,he⟩ := h b
  exact hb x hx m hm n he

theorem borel_below_mark {f : Tape → Tape} (hf : Measurable f) (hi : Invariant (Output f))
    {d : Mat I → Tape} (hd : Measurable d)
    (h : Cofinal fun x => ∃ m : Mat I, Mark x m ∧ degree (f x) ≤ degree (d m)) :
    PartI (Output f) := by
  apply borel_list hf hi (L := fun n m => readTape n (d m)) (fun n => (read_meas n).comp hd)
  intro b
  obtain ⟨x,hx,m,hm,he⟩ := h b
  obtain ⟨n,hn⟩ := read_iff.mpr he
  exact ⟨x,hx,m,hm,n,congrArg degree hn.symm⟩

#print axioms borel_list
#print axioms borel_below_mark
end Rows

end Martin
end
