import DncPageOne

/-!
# Four permutations and diagonal noncomputability

The statements in FourStatement.lean and FourPageOne.lean depend on
mathlib alone. Theorem page_one includes the explicit coordinate actions.
See DncReference.lean for the proofs of these statements, DncTheoremA.lean
and DncTheoremB.lean for the statements in terms of an acceptable
numbering and the jump, and DncArslanov.lean for relative completeness.
-/

namespace FourDNC

theorem four_permutations_dnc : FourStatement.FourPermutations := four_checked
theorem negative_sacks : FourStatement.Sacks := sacks_checked

#check page_one
#check theoremA
#check theoremAB
#check both_dichotomies
#check sacks_on_cone

#print axioms page_one
#print axioms Explicit.dnc_iff
#print axioms Explicit.jump_degree
#print axioms standard
#print axioms gen_pr
#print axioms law_product
#print axioms joint_estimation
#print axioms Numbering.halts_degree
#print axioms Numbering.lists
#print axioms lemma_4_1
#print axioms joint_exhausts
#print axioms lemma_6_1
#print axioms lemma_6_2_on_cone
#print axioms lemma_7_1_on_cone
#print axioms lemma_8_1
#print axioms positive_dnc
#print axioms both_dichotomies
#print axioms lemma_6_2
#print axioms lemma_7_1
#print axioms theoremA
#print axioms arslanov
#print axioms pointwise
#print axioms theoremB
#print axioms theoremAB
#print axioms sacks_on_cone
#print axioms sacks_post
#print axioms four_checked
#print axioms sacks_checked
#print axioms cofinal_four
#print axioms c_e_upper
#print axioms four_permutations_dnc
#print axioms negative_sacks

end FourDNC
