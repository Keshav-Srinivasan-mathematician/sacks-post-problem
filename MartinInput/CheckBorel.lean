import ReferenceBorel
import MartinBorel

/-! # Comparison with the Borel reference statement -/

set_option autoImplicit false
namespace Reference

theorem borel_checked : BorelResult := Martin.martin_borel

#print BorelResult
#check Martin.martin_borel
#print axioms borel_checked
end Reference
