import Mathlib.Computability.TuringDegree
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Cantor space and its total binary oracles -/
open scoped Computability
set_option autoImplicit false
noncomputable section
namespace Reference

abbrev Real := ℕ → Bool
def oracle (x : Real) : ℕ →. ℕ := fun n => Part.some (x n).toNat

end Reference
end
