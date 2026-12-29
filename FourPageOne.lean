import FourStatement

/-!
# The statements on page 1, with all four transformations specified

The only imports of FourStatement are from mathlib. An index e at x
returns a partial function on natural numbers. The assumptions on Φ
are consequences of acceptability. The proof also exhibits such a Φ.
-/

set_option autoImplicit false
open MeasureTheory FourStatement
open scoped Computability Classical
noncomputable section
namespace PageOne

abbrev Track := ℤ × ℕ
def pos (u v : Track) (k : ℕ) : ℕ :=
  Nat.pair (Nat.pair (Equiv.intEquivNat u.1) u.2)
    (Nat.pair (Nat.pair (Equiv.intEquivNat v.1) v.2) k)

/-- Reading a shifted sequence uses the inverse shift. -/
def back (u : Track) : Track := (u.1 - 1, u.2)

/-- Match row zero with its complement. The row enumeration is
0, -1, 1, -2, 2, ... . Skip the first row when decoding a partner. -/
def swapRow (u : Track) : Track :=
  if u.1 = 0 then
    (Equiv.intEquivNat.symm ((Nat.unpair u.2).1 + 1), (Nat.unpair u.2).2)
  else (0, Nat.pair (Equiv.intEquivNat u.1 - 1) u.2)

abbrev Actions := Bool → Bool → Equiv.Perm ℕ

def Specified (P : Actions) :=
  ∀ u v k,
    P false false (pos u v k) = pos (back u) v k ∧
    P false true  (pos u v k) = pos (swapRow u) v k ∧
    P true false  (pos u v k) = pos u (back v) k ∧
    P true true   (pos u v k) = pos u (swapRow v) k

def law (p : ℕ → Bias) : Measure RealSet :=
  product fun j => p (Nat.unpair (Nat.unpair j).2).2

abbrev ListOfPrograms := ℕ → RealSet → ℕ →. ℕ

structure Hypotheses (Φ : ListOfPrograms) : Prop where
  universal : ∀ x, (fun z => Φ (Nat.unpair z).1 x (Nat.unpair z).2) ≤ᵀ bits x
  covers : ∀ x (q : ℕ →. ℕ), q ≤ᵀ bits x → ∃ i, Φ i x = q
  specialize : ∀ i, ∃ j : ℕ → ℕ, Computable j ∧
    ∀ a x n, Φ (j a) x n = Φ i x (Nat.pair a n)
  halting_open : ∀ i n, IsOpen {x | (Φ i x n).Dom}

def W (Φ : ListOfPrograms) (i : ℕ) (x : RealSet) : RealSet :=
  fun n => decide (Φ i x n).Dom

def jump (Φ : ListOfPrograms) (x : RealSet) : RealSet :=
  fun e => decide (Φ e x e).Dom

def DNC (Φ : ListOfPrograms) (x y : RealSet) :=
  ∃ d : ℕ → ℕ, (fun n => Part.some (d n)) ≤ᵀ bits y ∧
    ∀ e m, m ∈ Φ e x e → d e ≠ m

def Y (f : RealSet → RealSet) (x : RealSet) := interleave x (f x)

def Symmetry (P : Actions) (B : RealSet) (f : RealSet → RealSet) :=
  ∀ x, bits B ≤ᵀ bits x → ∀ i j, bits (Y f (x ∘ P i j)) ≡ᵀ bits (Y f x)

def Below (x y : RealSet) := bits x ≤ᵀ bits y ∧ ¬bits y ≤ᵀ bits x

def NoIntermediate (Φ : ListOfPrograms) (B : RealSet) :=
  ¬ ∃ i, (∀ x y, bits B ≤ᵀ bits x → bits B ≤ᵀ bits y → bits x ≡ᵀ bits y →
                         bits (W Φ i x) ≡ᵀ bits (W Φ i y)) ∧
    ∀ x, bits B ≤ᵀ bits x → Below x (W Φ i x) ∧ Below (W Φ i x) (jump Φ x)

def TheoremsAB : Prop :=
  (∃ Φ, Hypotheses Φ) ∧
  ∃ P : Actions, Specified P ∧ Function.Injective (fun t : Bool × Bool => P t.1 t.2) ∧
    (∀ i j, Primrec (P i j) ∧ Primrec (P i j).symm) ∧
    ∀ B : RealSet, ∃ p : ℕ → Bias,
      (∀ k, (p (2*k) : ℝ) = (B k).toNat) ∧
      IsProbabilityMeasure (law p) ∧ (∀ᵐ x ∂law p, bits B ≤ᵀ bits x) ∧
      ∀ Φ, Hypotheses Φ →
        (∀ f : RealSet → RealSet, @Measurable _ _ (borel RealSet) (borel RealSet) f →
          Symmetry P B f →
            Xor' (∀ᵐ x ∂law p, bits (f x) ≤ᵀ bits x)
                 (∀ᵐ x ∂law p, DNC Φ x (Y f x))) ∧
        (∀ i, Symmetry P B (W Φ i) →
            Xor' (∀ᵐ x ∂law p, bits (W Φ i x) ≤ᵀ bits x)
                 (∀ᵐ x ∂law p, bits (jump Φ x) ≤ᵀ bits (Y (W Φ i) x))) ∧
        NoIntermediate Φ B

end PageOne
end
