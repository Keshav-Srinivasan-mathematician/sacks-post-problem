import FourPermutationsDNC
import FourConeCheck
import DncExampleCheck

/-!
# Further consequences

The finite REA criterion, the bounded-change conversion and the
truth-table low basis argument are proved locally. DncCone imports
the game-theoretic cone theorem. DncPartI also imports the supplied
proof of Borel Part I.
-/

namespace FourDNC

#check cone_checked
#check upper_checked
#check trichotomy_checked
#check corollary_11_1
#check corollary_11_2
#check finite_endpoint
#check corollary_13_1
#check superlow_example
#check example_checked

#print axioms Martin.borel_cone
#print axioms Martin.martin_borel
#print axioms finite_iff
#print axioms cone_checked
#print axioms upper_checked
#print axioms trichotomy_checked
#print axioms level_step_iff
#print axioms finite_rea_complete
#print axioms finite_rea_pointwise
#print axioms nce_level
#print axioms corollary_11_1
#print axioms corollary_11_2
#print axioms finite_endpoint
#print axioms finite_no_middle
#print axioms nce_no_middle
#print axioms corollary_13_1
#print axioms Basis.choose_low
#print axioms superlow_example
#print axioms example_checked

end FourDNC
