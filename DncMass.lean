import DncWords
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

/-! Diagonal weight bounds, including the union over adaptively selected
lengths. Our round n uses a word of length n+1. -/

def mass (p : Cube) (e : ℕ) (s : Finset Word) :=
  ∑ w ∈ s, weight p e (encode w)

def allowance (p : Cube) (e n : ℕ) :=
  rad (n+1) + mass p e (vocab (n+1)).toFinset

def eps (e : ℕ) := rad (e+4)

def Light (p : Cube) (e n r : ℕ) (w : Word) :=
  mass p e (balls (n+1) r w).toFinset < eps e * allowance p e n

variable {Φ : Numbering} {B : Tape} {p : Cube} {e n : ℕ}

theorem mass_pos (p : Cube) (e : ℕ) (s : Finset Word) : 0 ≤ mass p e s :=
  Finset.sum_nonneg (fun _ _ => weight_nn _ _ _)

theorem mass_mono {s t : Finset Word} (h : s ⊆ t) : mass p e s ≤ mass p e t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => weight_nn _ _ _)

theorem Total_mass (hp : Majorant Φ B p) (e : ℕ) (s : Finset Word) : mass p e s ≤ 1 := by
  have h := hp.budget e (s.image encode)
  rw [Finset.sum_image (encode_injective.injOn)] at h
  exact h

theorem allowance_pos (p : Cube) (e n : ℕ) : 0 < allowance p e n :=
  add_pos_of_pos_of_nonneg (rad_pos _) (mass_pos _ _ _)

theorem allowance_bound (hp : Majorant Φ B p) (e : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, allowance p e n ≤ 2 := by
  have hd : (s : Set ℕ).PairwiseDisjoint (fun n => (vocab (n+1)).toFinset) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    have h₁ := (mem_vocab.mp (List.mem_toFinset.mp hw)).1
    have h₂ := (mem_vocab.mp (List.mem_toFinset.mp hw')).1
    exact hij (Nat.succ.inj (h₁.symm.trans h₂))
  have hs := Total_mass hp e (s.biUnion (fun n => (vocab (n+1)).toFinset))
  unfold mass at hs
  rw [Finset.sum_biUnion hd] at hs
  have ht : HasSum (fun n => rad (n+1)) 1 := by
    have h := rad_sum.mul_right (1/2)
    rw [show (2:ℝ) * (1/2) = 1 by norm_num] at h
    simpa only [rad,pow_succ] using h
  have h₁ := ht.summable.sum_le_tsum s (fun i _ => (rad_pos _).le)
  rw [ht.tsum_eq] at h₁
  unfold allowance mass
  rw [Finset.sum_add_distrib]
  linarith

theorem allow_sum (hp : Majorant Φ B p) (e : ℕ) :
    ∃ a : ℝ, HasSum (allowance p e) a ∧ a ≤ 2 := by
  have h := summable_of_sum_le (f := allowance p e)
    (fun i => (allowance_pos p e i).le) (allowance_bound hp e)
  exact ⟨_,h.hasSum,h.tsum_le_of_sum_le (allowance_bound hp e)⟩

theorem light_mono {r s : ℕ} {v w : Word} (h : Close (n+1) s v w)
    (hw : Light p e n (r+s) w) : Light p e n r v :=
  lt_of_le_of_lt (mass_mono (balls_sub h)) hw

def errAt (Φ : Numbering) (p : Cube) (a : ℕ → ℕ) (e n : ℕ) : Set Tape :=
  {x | Light p e n 1 (prefixOf a (n+1)) ∧ ∃ w ∈ balls (n+1) 1 (prefixOf a (n+1)),
    encode w ∈ Φ.eval e x e}

def errAll (Φ : Numbering) (p : Cube) (a : ℕ → ℕ) :=
  ⋃ e, ⋃ n, errAt Φ p a e n

theorem err_bound (hp : Majorant Φ B p) (a : ℕ → ℕ) :
    (law p).real (errAll Φ p a) ≤ 1/4 := by
  have one (e n : ℕ) : (law p).real (errAt Φ p a e n) ≤ eps e * allowance p e n := by
    by_cases h : Light p e n 1 (prefixOf a (n+1))
    · let s := (balls (n+1) 1 (prefixOf a (n+1))).toFinset
      have sub : errAt Φ p a e n ⊆ ⋃ w ∈ s, converges Φ e (encode w) := by
        rintro x ⟨_,w,hw,hh⟩
        exact mem_iUnion₂.mpr ⟨w,List.mem_toFinset.mpr hw,hh⟩
      apply (measureReal_mono sub).trans
      apply (measureReal_biUnion_finset_le s (fun w => converges Φ e (encode w))).trans
      exact (Finset.sum_le_sum (fun w _ => hp.dominates e (encode w))).trans h.le
    · rw [show errAt Φ p a e n = ∅ by ext; simp [errAt,h],measureReal_empty]
      exact mul_nonneg (rad_pos _).le (allowance_pos _ _ _).le
  have allLengths (e : ℕ) : (law p).real (⋃ n,errAt Φ p a e n) ≤ eps e * 2 := by
    obtain ⟨r,hr,ht⟩ := allow_sum hp e
    exact (union_bound (one e) (hr.mul_left _)).trans (mul_le_mul_of_nonneg_left ht (rad_pos _).le)
  have h : HasSum (fun e => eps e * 2) (1/4) := by
    have h := (rad_sum.mul_right ((1/2)^4)).mul_right 2
    rw [show (2:ℝ) * (1/2)^4 * 2 = 1/4 by norm_num] at h
    simpa only [eps,rad,pow_add] using h
  exact union_bound allLengths h

theorem avoid_codes {x : Tape} {a : ℕ → ℕ} (hx : x ∉ errAll Φ p a)
    {w : Word} (hm : w ∈ vocab (n+1)) (hw : Close (n+1) 1 w (prefixOf a (n+1)))
    (hl : Light p e n 2 w) : encode w ∉ Φ.eval e x e := by
  intro h
  exact hx (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨n,
    light_mono (r := 1) hw.symm hl,w,mem_balls.mpr ⟨hm,hw⟩,h⟩⟩)

end FourDNC
end
