import FourPageOne

/-!
# The example on page 14

The two jumps use the very same list of programs as the diagonal test.
A truth table gives a finite list of sufficient conditions, where each
condition is a finite conjunction of questions with specified answers.
-/

set_option autoImplicit false
open FourStatement
open scoped Computability
noncomputable section
namespace PageOne

def TruthTable (y x : RealSet) : Prop :=
  ∃ t : ℕ → List (List (ℕ × Bool)), Computable t ∧
    ∀ n, y n = true ↔ ∃ c ∈ t n, ∀ a ∈ c, x a.1 = a.2

def LowExample : Prop :=
  ∀ Φ, Hypotheses Φ → ∀ x : RealSet, ∃ d : RealSet,
    (∀ e m, m ∈ Φ e x e → (d e).toNat ≠ m) ∧
    let z := interleave x d
    TruthTable (jump Φ z) (jump Φ x) ∧
    Below x z ∧ Below z (jump Φ x) ∧ DNC Φ x z

end PageOne
end
