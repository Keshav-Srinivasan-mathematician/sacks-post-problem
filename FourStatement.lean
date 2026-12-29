import Mathlib.Computability.TuringDegree
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# A standalone statement in mathlib

This file can be checked without the proof. Real-valued probability
parameters may include 0 and 1. The first Boolean selects a track and
the second selects a permutation.

The formulation of diagonal noncomputability avoids a choice of machine
numbering. In particular, take q(e) to be the computation of program e
at e. Conversely, a DNC function can avoid any one partial function
by compiling a program that ignores its input for each argument.

The c.e. assertion is pointwise. For every c.e. upper bound of the
joined output, the join with that bound computes every relative c.e.
set. Choosing the output itself gives the c.e. dichotomy.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Computability
noncomputable section
namespace FourStatement

abbrev RealSet := ℕ → Bool
abbrev Bias := Set.Icc (0 : ℝ) 1
def bits (x : RealSet) : ℕ →. ℕ := fun n => Part.some (x n).toNat
def interleave (x y : RealSet) : RealSet := fun j =>
  if j % 2 = 0 then x (j/2) else y (j/2)

def product (p : ℕ → Bias) : Measure RealSet :=
  Measure.infinitePi fun i =>
    (PMF.bernoulli (ENNReal.ofReal (p i).val)
      (by simpa using ENNReal.ofReal_le_ofReal (p i).property.2)).toMeasure

def CEIn (x a : RealSet) : Prop :=
  ∃ q : ℕ →. ℕ, q ≤ᵀ bits x ∧ ∀ n, a n = true ↔ (q n).Dom

def Avoid (x y : RealSet) : Prop :=
  ∀ q : ℕ →. ℕ, q ≤ᵀ bits x → ∃ d : ℕ → ℕ,
    (fun n => Part.some (d n)) ≤ᵀ bits y ∧ ∀ n m, m ∈ q n → d n ≠ m

def FourPermutations : Prop :=
  ∃ P : Bool → Bool → Equiv.Perm ℕ,
    (∀ i j, Primrec (P i j) ∧ Primrec (P i j).symm) ∧
    ∀ B : RealSet, ∃ p : ℕ → Bias,
      IsProbabilityMeasure (product p) ∧
      (∀ᵐ x ∂product p, bits B ≤ᵀ bits x) ∧
      ∀ f : RealSet → RealSet,
        @Measurable _ _ (borel RealSet) (borel RealSet) f →
        (∀ x, bits B ≤ᵀ bits x → ∀ i j,
          bits (interleave x (f x)) ≡ᵀ
          bits (interleave (x ∘ P i j) (f (x ∘ P i j)))) →
        Xor' (∀ᵐ x ∂product p, bits (f x) ≤ᵀ bits x)
          (∀ᵐ x ∂product p, Avoid x (interleave x (f x)) ∧
            ∀ a, CEIn x a → bits (f x) ≤ᵀ bits (interleave x a) →
            ∀ w, CEIn x w → bits w ≤ᵀ bits (interleave x a))

def Sacks : Prop :=
  ¬ ∃ (B : RealSet) (f : RealSet → RealSet),
    @Measurable _ _ (borel RealSet) (borel RealSet) f ∧
    (∀ x y, bits B ≤ᵀ bits x → bits B ≤ᵀ bits y → bits x ≡ᵀ bits y →
      bits (f x) ≡ᵀ bits (f y)) ∧
    ∀ x, bits B ≤ᵀ bits x → CEIn x (f x) ∧
      bits x ≤ᵀ bits (f x) ∧ ¬ bits (f x) ≤ᵀ bits x ∧
      ∃ w, CEIn x w ∧ ¬ bits w ≤ᵀ bits (f x)

end FourStatement
