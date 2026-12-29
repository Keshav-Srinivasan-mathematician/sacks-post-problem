import DncMass
open MeasureTheory Set TopologicalSpace
open Filter hiding join
open SacksChecks SacksChecks.Effective SacksChecks.Effective.Oracle
open Encodable
open scoped Computability Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace FourDNC

/-! Finite version of Lemma 8.1. If no prefix sufficed as advice,
we could pack arbitrarily many heavy, pairwise disjoint balls into
*every sufficiently large level*. This avoids building a tree of
infinite paths, and gives a finite test for the recovery procedure. -/

variable {p : Cube} {e n : ℕ}

theorem packing_bound {s : Finset Word}
    (heavy : ∀ w ∈ s, ¬Light p e n 3 w)
    (sep : (s : Set Word).PairwiseDisjoint (fun w => (balls (n+1) 3 w).toFinset)) :
    (s.card : ℝ) ≤ 1 / eps e := by
  have sub : s.biUnion (fun w => (balls (n+1) 3 w).toFinset) ⊆ (vocab (n+1)).toFinset := by
    intro v hv
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hv
    exact balls_voc _ _ _ hw
  have h : (s.card : ℝ) * eps e * allowance p e n ≤ allowance p e n := by
    calc
      _ = ∑ _w ∈ s, eps e * allowance p e n := by simp [mul_assoc]
      _ ≤ ∑ w ∈ s, mass p e (balls (n+1) 3 w).toFinset :=
        Finset.sum_le_sum fun w hw => le_of_not_gt (heavy w hw)
      _ = mass p e (s.biUnion (fun w => (balls (n+1) 3 w).toFinset)) :=
        (Finset.sum_biUnion sep).symm
      _ ≤ mass p e (vocab (n+1)).toFinset := mass_mono sub
      _ ≤ allowance p e n := le_add_of_nonneg_left (rad_pos (n+1)).le
  exact (le_div_iff₀ (show 0 < eps e from rad_pos _)).mpr
    (le_of_mul_le_mul_right (h.trans (one_mul _).symm.le) (allowance_pos _ _ _))

theorem finite_packing (p : Cube) (e : ℕ) (a : ℕ → ℕ) :
    ∃ L, ∀ j, ∃ n, L ≤ n+1 ∧ j ≤ n ∧ ∀ w ∈ vocab (n+1),
      Close L 0 w (prefixOf a L) → ¬Near 6 (atD w j) (a j) → Light p e n 3 w := by
  by_contra! bad
  have pack (k : ℕ) : ∃ L, ∀ n : ℕ, L ≤ n → ∃ s : Finset Word, s.card = k ∧
      (∀ w ∈ s, ¬Light p e n 3 w ∧ ∃ i < L, ¬Near 6 (atD w i) (a i)) ∧
      (s : Set Word).PairwiseDisjoint (fun w => (balls (n+1) 3 w).toFinset) := by
    induction k with
    | zero => exact ⟨0,fun _ _ => ⟨∅,by simp⟩⟩
    | succ k ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨j,hj⟩ := bad L
      refine ⟨L+j+1,fun n hn => ?_⟩
      obtain ⟨s,hs,heavy,sep⟩ := hL n (by omega)
      obtain ⟨w,_,hw,far,t⟩ := hj n (by omega) (by omega)
      have eq (i : ℕ) (hi : i < L) : atD w i = a i := by
        have := hw i hi
        rw [at_prefix a hi] at this
        unfold Near at this
        omega
      have out : w ∉ s := by
        intro h
        obtain ⟨i,hi,hf⟩ := (heavy w h).2
        rw [eq i hi] at hf
        exact hf ⟨by omega,by omega⟩
      have dis (v : Word) (hv : v ∈ s) :
          Disjoint (balls (n+1) 3 w).toFinset (balls (n+1) 3 v).toFinset := by
        obtain ⟨i,hi,hf⟩ := (heavy v hv).2
        refine Finset.disjoint_left.mpr ?_
        intro z hz hz'
        have h := (mem_balls.mp (List.mem_toFinset.mp hz)).2
        have h' := (mem_balls.mp (List.mem_toFinset.mp hz')).2
        rw [← eq i hi] at hf
        exact hf ((h'.symm.plus h) i (by omega))
      refine ⟨insert w s,by rw [Finset.card_insert_of_notMem out,hs],?_,?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | h
        · exact ⟨t,j,by omega,far⟩
        · obtain ⟨t',i,hi,hd⟩ := heavy v h
          exact ⟨t',i,by omega,hd⟩
      · intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact dis v ((Finset.mem_insert.mp hv).resolve_left (Ne.symm hne))
        rcases Finset.mem_insert.mp hv with rfl | h'
        · exact (dis u h).symm
        · exact sep h h' hne
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / eps e)
  obtain ⟨L,hL⟩ := pack k
  obtain ⟨s,hs,h₁,h₂⟩ := hL L le_rfl
  have h := packing_bound (fun w hw => (h₁ w hw).1) h₂
  rw [hs] at h
  exact hk.not_ge h

end FourDNC
end
