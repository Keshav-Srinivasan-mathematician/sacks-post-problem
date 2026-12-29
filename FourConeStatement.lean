import FourStatement

/-!
# Statements of the three cone consequences

Only the definitions from the mathlib-only statement are used.
In particular the sequence of enumerations in FiniteREA can be
different at every input. Completeness for all relative c.e. sets
is the formulation of computing the jump.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Computability
noncomputable section
namespace FourStatement

def OnCone (P : RealSet → Prop) := ∃ b, ∀ x, bits b ≤ᵀ bits x → P x

def Invariant (b : RealSet) (g : RealSet → RealSet) :=
  ∀ x y, bits b ≤ᵀ bits x → bits b ≤ᵀ bits y → bits x ≡ᵀ bits y →
    bits (g x) ≡ᵀ bits (g y)

def Joined (f : RealSet → RealSet) (x : RealSet) := interleave x (f x)

/-- A tower is a finite sequence of successive joins, each adding a
set c.e. in the preceding term. The tail after n is irrelevant. -/
def FiniteREA (x z : RealSet) :=
  ∃ n : ℕ, ∃ u : ℕ → RealSet, u 0 = x ∧
    (∀ i < n, ∃ a, CEIn (u i) a ∧ u (i+1) = interleave (u i) a) ∧
    bits z ≡ᵀ bits (u n)

def ConeDichotomy :=
  ∀ (b : RealSet) (f : RealSet → RealSet),
    @Measurable _ _ (borel RealSet) (borel RealSet) f →
    Invariant b (Joined f) →
    Xor' (OnCone fun x => bits (f x) ≤ᵀ bits x)
         (OnCone fun x => Avoid x (Joined f x))

def FiniteUpperBounds :=
  ∀ (b : RealSet) (f : RealSet → RealSet),
    @Measurable _ _ (borel RealSet) (borel RealSet) f →
    Invariant b (Joined f) →
    (OnCone fun x => ¬bits (f x) ≤ᵀ bits x) →
    ∃ c, bits b ≤ᵀ bits c ∧ ∀ x, bits c ≤ᵀ bits x →
      ∀ z, FiniteREA x z → bits (Joined f x) ≤ᵀ bits z →
      ∀ a, CEIn x a → bits a ≤ᵀ bits z

def Trichotomy :=
  ∀ (b : RealSet) (f : RealSet → RealSet),
    @Measurable _ _ (borel RealSet) (borel RealSet) f →
    Invariant b f →
    let C := ∃ y, OnCone fun x => bits (f x) ≡ᵀ bits y
    let I := OnCone fun x => bits (f x) ≡ᵀ bits x
    let H := OnCone fun x => bits x ≤ᵀ bits (f x) ∧ ¬bits (f x) ≤ᵀ bits x ∧ Avoid x (f x)
    (C ∨ I ∨ H) ∧ ¬ (C ∧ I) ∧ ¬ (C ∧ H) ∧ ¬ (I ∧ H)

end FourStatement
end
