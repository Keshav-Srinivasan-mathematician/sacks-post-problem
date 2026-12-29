import ReferenceOracles

/-! # Borel statement using mathlib alone -/
open scoped Computability
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace Reference

def BorelResult : Prop :=
  ∀ f : Real → Real, @Measurable _ _ (borel Real) (borel Real) f →
    (∀ x y, (oracle x ≡ᵀ oracle y) → (oracle (f x) ≡ᵀ oracle (f y))) →
    (∃ b y, ∀ x, (oracle b ≤ᵀ oracle x) → (oracle (f x) ≡ᵀ oracle y)) ∨
    (∃ b, ∀ x, (oracle b ≤ᵀ oracle x) → (oracle x ≤ᵀ oracle (f x)))

end Reference
end
