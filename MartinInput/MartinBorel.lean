-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import BorelPartI

/-! # Martin's conjecture, Part I, for Borel functions on Cantor space

The statement below uses mathlib's oracle reducibility directly. Both
measurable spaces are explicitly the Borel sigma algebra of the product
topology on binary sequences. No game, selection, or regularity
hypotheses occur in the statement.
-/
open scoped Computability
open MartinArchiveChecks.Effective.Oracle
set_option autoImplicit false
namespace Martin

/-- A real used as a total binary oracle. -/
abbrev bits (x : ℕ → Bool) : ℕ →. ℕ := fun i => Part.some (x i).toNat

theorem bits_equiv {x y : ℕ → Bool} : (bits x ≡ᵀ bits y) ↔ degree x = degree y := by
  rw [le_antisymm_iff]
  rfl

/-- Any Borel Turing-invariant function on Cantor space is constant
in degree on a Turing cone or lies above the identity there. -/
theorem martin_borel (f : (ℕ → Bool) → (ℕ → Bool))
    (hf : @Measurable _ _ (borel (ℕ → Bool)) (borel (ℕ → Bool)) f)
    (hi : ∀ x y, (bits x ≡ᵀ bits y) → (bits (f x) ≡ᵀ bits (f y))) :
    (∃ b y, ∀ x, (bits b ≤ᵀ bits x) → (bits (f x) ≡ᵀ bits y)) ∨
    (∃ b, ∀ x, (bits b ≤ᵀ bits x) → (bits x ≤ᵀ bits (f x))) := by
  have hm : Measurable f := by
    rw [← BorelSpace.measurable_eq (α := ℕ → Bool)] at hf
    exact hf
  have hinv : Invariant (Output f) :=
    fun {x y} h => bits_equiv.mp (hi x y (bits_equiv.mpr h))
  rcases borel_partI hm hinv with ⟨c,b,hb⟩|⟨b,hb⟩
  · exact Or.inl ⟨b,f b,fun x hx => bits_equiv.mpr ((hb x hx).trans (hb b le_rfl).symm)⟩
  · exact Or.inr ⟨b,hb⟩

#check martin_borel
#print axioms martin_borel
end Martin
