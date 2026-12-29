-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Sparse

/-! # Finite randomized choices

A finite binary tree of natural numbers consumes a variable number
of tape bits. Its value is the fair average of the leaf payoffs,
weighted by the probability of reaching each leaf.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Mixture
open Cyl

inductive Lot where
  | leaf (d : ℕ)
  | fork (left right : Lot)

namespace Lot

def mean (T : Lot) (f : ℕ → ℝ) : ℝ :=
  match T with
  | leaf d => f d
  | fork L R => (L.mean f + R.mean f) / 2

def options : Lot → Finset ℕ
  | leaf d => {d}
  | fork L R => L.options ∪ R.options

theorem mean_const (T : Lot) (c : ℝ) : T.mean (fun _ => c) = c := by
  induction T with
  | leaf _ => rfl
  | fork L R hl hr => rw [mean,hl,hr]; ring

theorem mean_add (T : Lot) (f g : ℕ → ℝ) :
    T.mean (fun i => f i + g i) = T.mean f + T.mean g := by
  induction T with
  | leaf _ => rfl
  | fork L R hl hr => simp only [mean,hl,hr]; ring

theorem mean_sub (T : Lot) (f g : ℕ → ℝ) :
    T.mean (fun i => f i - g i) = T.mean f - T.mean g := by
  induction T with
  | leaf _ => rfl
  | fork L R hl hr => simp only [mean,hl,hr]; ring

theorem mean_le (T : Lot) {f g : ℕ → ℝ} (h : ∀ i ∈ T.options, f i ≤ g i) :
    T.mean f ≤ T.mean g := by
  induction T with
  | leaf d => exact h d (by simp [options])
  | fork L R hl hr =>
    rw [mean,mean]
    exact div_le_div_of_nonneg_right (add_le_add
      (hl fun i hi => h i (Finset.mem_union_left _ hi))
      (hr fun i hi => h i (Finset.mem_union_right _ hi))) (by norm_num)

theorem mean_bound (T : Lot) {f : ℕ → ℝ} {c : ℝ} (h : ∀ i ∈ T.options, f i ≤ c) :
    T.mean f ≤ c := (T.mean_le (g := fun _ => c) h).trans_eq (T.mean_const _)

def draw : Lot → ℕ → Tape → ℕ × ℕ
  | leaf d, k, _ => (d,k)
  | fork L R, k, r => if r k then R.draw (k+1) r else L.draw (k+1) r

theorem draw_mem (T : Lot) (k r) : (T.draw k r).1 ∈ T.options := by
  induction T generalizing k with
  | leaf _ => simp [draw,options]
  | fork L R hl hr =>
    rw [draw]
    split
    · exact Finset.mem_union_right _ (hr _)
    · exact Finset.mem_union_left _ (hl _)

theorem draw_le (T : Lot) (k r) : k ≤ (T.draw k r).2 := by
  induction T generalizing k with
  | leaf _ => exact le_rfl
  | fork L R hl hr =>
    rw [draw]
    split
    · exact (Nat.le_succ _).trans (hr _)
    · exact (Nat.le_succ _).trans (hl _)

theorem draw_agree (T : Lot) {k r s} (h : s ∈ cell (T.draw k r).2 r) :
    T.draw k s = T.draw k r := by
  induction T generalizing k with
  | leaf _ => rfl
  | fork L R hl hr =>
    simp only [draw] at h ⊢
    split at h
    · next he =>
      rw [h k (R.draw_le _ _),if_pos he,if_pos he]
      exact hr h
    · next he =>
      rw [h k (L.draw_le _ _),if_neg he,if_neg he]
      exact hl h

end Lot
def Cover (s : Set Tape) (k : ℕ) (r : Tape) (v : ℝ) :=
  (7/8:ℝ) * coin.real (s ∩ cell k r) ≤ v * coin.real (cell k r)

variable {s : Set Tape} {k : ℕ} {r : Tape} {a b : ℝ}

theorem Cover.mono (h : Cover s k r a) (hle : a ≤ b) : Cover s k r b :=
  le_trans h (mul_le_mul_of_nonneg_right hle measureReal_nonneg)

theorem Cover.high (h : Cover s k r a) {c : ℝ} (hbig : Big s c k r) :
    7/8 * c < a := by
  refine lt_of_mul_lt_mul_right ?_ (measureReal_nonneg (μ := coin) (s := cell k r))
  rw [mul_assoc]
  exact (mul_lt_mul_of_pos_left hbig (by norm_num : (0:ℝ) < 7/8)).trans_le h

theorem Cover.join (hs : MeasurableSet s) (h : Cover s (k+1) r a)
    (h' : Cover s (k+1) (flip k r) b) : Cover s k r ((a+b)/2) := by
  unfold Cover at *
  rw [split_total,split_mass _ hs,equal_mass] 
  rw [equal_mass] at h
  linarith

theorem Lot.cover (T : Lot) (hs : MeasurableSet s) (f : ℕ → ℝ)
    (h : ∀ t ∈ cell k r, Cover s (T.draw k t).2 t (f (T.draw k t).1)) :
    Cover s k r (T.mean f) := by
  induction T generalizing k r with
  | leaf d => exact h r (mem _ _)
  | fork L R hl hr =>
    have children : ∀ t ∈ cell k r, Cover s (k+1) t
        (if t k then R.mean f else L.mean f) := by
      intro t ht
      split
      · next he =>
        apply hr
        intro z hz
        have hy := h z (sub (Nat.le_succ _) ht hz)
        simp only [Lot.draw,hz k (Nat.lt_succ_self k),he,if_true] at hy
        exact hy
      · next he =>
        apply hl
        intro z hz
        have hy := h z (sub (Nat.le_succ _) ht hz)
        simp only [Lot.draw,hz k (Nat.lt_succ_self k),he,if_false] at hy
        exact hy
    have h' := Cover.join hs (children r (mem _ _)) (children _ (flip_mem _ _))
    cases he : r k <;> simpa [Lot.mean,flipped,he,add_comm] using h'

theorem Lot.big (T : Lot) (hs : MeasurableSet s) (h : Big s a k r) :
    ∃ t ∈ cell k r, Big s a (T.draw k t).2 t := by
  induction T generalizing k r with
  | leaf d => exact ⟨r,mem k r,h⟩
  | fork L R hl hr =>
    obtain ⟨t,ht,ht'⟩ := descend hs h
    by_cases he : t k = true
    · obtain ⟨z,hz,hz'⟩ := hr ht'
      refine ⟨z,sub (Nat.le_succ _) ht hz,?_⟩
      simpa only [Lot.draw,hz k (Nat.lt_succ_self _),he,if_true] using hz'
    · obtain ⟨z,hz,hz'⟩ := hl ht'
      refine ⟨z,sub (Nat.le_succ _) ht hz,?_⟩
      simpa only [Lot.draw,hz k (Nat.lt_succ_self _),he,if_false] using hz'

#print axioms Lot.cover

theorem big_children (hs : MeasurableSet s) (h : Big s (15/16) k r) (b : Bool) :
    ∃ t ∈ cell k r, t k = b ∧ Big s (7/8) (k+1) t := by
  have h₀ := measureReal_mono (μ := coin) (inter_subset_right (s := s) (t := cell (k+1) r))
  have h₁ := measureReal_mono (μ := coin)
    (inter_subset_right (s := s) (t := cell (k+1) (flip k r)))
  rw [Big,split_total,split_mass _ hs] at h
  have e := equal_mass k r
  by_cases hb : r k = b
  · exact ⟨r,mem _ _,hb,by unfold Big; linarith⟩
  · refine ⟨_,flip_mem k r,?_,by unfold Big; linarith⟩
    rw [flipped]
    cases b <;> cases he : r k <;> simp_all

end Mixture

end Martin
end
