-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Successor
import TestFns

/-! # Conditioning by independent resampling

The past at a row i consists of the rows strictly below i. The
conditional mean here is a specified function at every point, obtained
by filling all remaining rows with an independent matrix.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Rows
variable {I Z : Type} [LinearOrder I] {l i j : I} {m z y : Mat I}

def Past (l : I) (f : Mat I → Z) := ∀ ⦃m z⦄, pre l m = pre l z → f m = f z

theorem pre_sub (h : l ≤ i) (he : pre i m = pre i z) : pre l m = pre l z :=
  pre_eq.mpr fun _ hk => pre_eq.mp he _ (hk.trans_le h)

theorem Past.mono {f : Mat I → Z} (hf : Past l f) (h : l ≤ i) : Past i f :=
  fun _ _ he => hf (pre_sub h he)

def splice (i : I) (m w : Mat I) := mix i (pre i m) w

theorem splice_ct (i : I) : Continuous (fun p : Mat I × Mat I => splice i p.1 p.2) :=
  (mix_ct i).comp (((pre_ct i).comp continuous_fst).prodMk continuous_snd)

@[simp] theorem pre_splice (i : I) (m z : Mat I) :
    pre i (splice i m z) = pre i m := pre_mix _ _ _

@[simp] theorem splice_self (i : I) (m : Mat I) : splice i m m = m := mix_pre _ _

theorem Past.splice_eq {f : Mat I → Z} (hf : Past l f) (h : l ≤ i) (m w) :
    f (splice i m w) = f m := hf.mono h (pre_splice _ _ _)

theorem splice_congr (he : pre i m = pre i z) (w) : splice i m w = splice i z w := by
  rw [splice,splice,he]

theorem row_splice (i j : I) (m z : Mat I) :
    row j (splice i m z) = if j < i then row j m else row j z := by
  by_cases h : j < i <;> funext n <;> simp [splice,mix,pre,row,h]

theorem pre_splice_le (h : j ≤ i) (m z : Mat I) : pre j (splice i m z) = pre j m :=
  pre_sub h (pre_splice _ _ _)

theorem pre_splice_right (he : pre i m = pre i z) (j : I) :
    pre i (splice j y m) = pre i (splice j y z) := by
  apply pre_eq.mpr
  intro k hk
  rw [row_splice,row_splice,pre_eq.mp he k hk]

theorem splice_splice (h : l ≤ i) (m z y : Mat I) :
    splice l m (splice i z y) = splice i (splice l m z) y := by
  apply ext
  intro k
  by_cases hk : k < l
  · simp [row_splice,hk,hk.trans_le h]
  · simp [row_splice,hk]

theorem splice_later (h : l ≤ i) (m z y : Mat I) :
    splice l (splice i m z) y = splice l m y := splice_congr (pre_splice_le h _ _) _

theorem splice_put (h : l ≤ i) (m z : Mat I) (u) :
    splice l m (put i z u) = put i (splice l m z) u := by
  apply ext
  intro k
  by_cases hk : k = i
  · simp [hk,row_splice,h.not_gt]
  · simp [hk,row_splice]

theorem pre_put_le (h : l ≤ i) (z : Mat I) (u) :
    pre l (put i z u) = pre l z := pre_sub h (pre_put _ _ _)

theorem finite_rows {f : Mat I → Z} (hf : IsLocallyConstant f) :
    ∃ s : Finset I, ∀ m z, (∀ k ∈ s, row k m = row k z) → f m = f z := by
  obtain ⟨s,hs⟩ := lc_bits hf
  refine ⟨s.image (fun p => (ofLex p).1),fun m z h => hs m z (fun p hp => ?_)⟩
  exact congrFun (h (ofLex p).1 (Finset.mem_image_of_mem _ hp)) (ofLex p).2

theorem past_lc [NoMaxOrder I] [Nonempty I] {f : Mat I → Z} (hf : IsLocallyConstant f) :
    ∃ i, Past i f := by
  obtain ⟨s,hs⟩ := finite_rows hf
  obtain ⟨k,hk⟩ := s.exists_le
  obtain ⟨i,hi⟩ := exists_gt k
  exact ⟨i,fun m z he => hs m z fun j hj => pre_eq.mp he _ ((hk j hj).trans_lt hi)⟩

variable [Countable I]

theorem splice_pmp (i : I) :
    MeasurePreserving (fun p : Mat I × Mat I => splice i p.1 p.2)
      ((law I).prod (law I)) (law I) :=
  (mix_pmp i).comp ((pre_pmp i).prod (MeasurePreserving.id _))

def mean (i : I) (f : Mat I → ℝ) (m : Mat I) :=
  ∫ w, f (splice i m w) ∂law I

variable {f g : Mat I → ℝ}

omit [Countable I] in
theorem splice_lc {f : Mat I → Z} (hf : IsLocallyConstant f) (i : I) :
    IsLocallyConstant (fun m w => f (splice i m w)) :=
  lc_curry (hf.comp_continuous (splice_ct i))

omit [Countable I] in
theorem mean_lc (i : I) (hf : IsLocallyConstant f) : IsLocallyConstant (mean i f) :=
  (splice_lc hf i).comp fun t => ∫ w, t w ∂law I

omit [Countable I] in
theorem mean_past (i : I) (f : Mat I → ℝ) : Past i (mean i f) := by
  intro m z he
  simp only [mean,splice,he]

omit [Countable I] in
theorem mean_eq (hf : Past i f) (m : Mat I) : mean i f m = f m := by
  simp only [mean,hf.splice_eq le_rfl]
  simp

omit [Countable I] in
theorem mean_mul (hf : Past i f) (g : Mat I → ℝ) (m : Mat I) :
    mean i (fun x => f x * g x) m = f m * mean i g m := by
  simp only [mean,hf.splice_eq le_rfl,integral_const_mul]

theorem mean_int (i : I) (hf : TestFn f) :
    (∫ m, f m ∂law I) = ∫ m, mean i f m ∂law I := hf.resample (splice_pmp i)

theorem mean_mono (hf : TestFn f) (hg : TestFn g) (h : ∀ m, f m ≤ g m) (i : I) (m) :
    mean i f m ≤ mean i g m := by
  have hc := ((splice_ct i).comp
    ((continuous_const (y := m)).prodMk continuous_id)).measurable
  exact integral_mono (hf.comp hc).int (hg.comp hc).int (fun _ => h _)

omit [Countable I] in
theorem mean_const (i : I) (a : ℝ) (m) : mean i (fun _ => a) m = a := by simp [mean]

theorem mean_add (hf : TestFn f) (hg : TestFn g) (i : I) (m) :
    mean i (fun x => f x + g x) m = mean i f m + mean i g m := by
  have hc := ((splice_ct i).comp
    ((continuous_const (y := m)).prodMk continuous_id)).measurable
  exact integral_add (hf.comp hc).int (hg.comp hc).int

theorem mean_sub (hf : TestFn f) (hg : TestFn g) (i : I) (m) :
    mean i (fun x => f x - g x) m = mean i f m - mean i g m := by
  have hc := ((splice_ct i).comp
    ((continuous_const (y := m)).prodMk continuous_id)).measurable
  exact integral_sub (hf.comp hc).int (hg.comp hc).int

def smooth (i : I) (f : Mat I → ℝ) (m : Mat I) := ∫ u, f (put i m u) ∂coin

omit [Countable I] [LinearOrder I] in
theorem put_lc {f : Mat I → Z} (hf : IsLocallyConstant f) (i : I) :
    IsLocallyConstant (fun m u => f (put i m u)) :=
  lc_curry (hf.comp_continuous (put_ct i))

omit [Countable I] [LinearOrder I] in
theorem smooth_lc (i : I) (hf : IsLocallyConstant f) : IsLocallyConstant (smooth i f) :=
  (put_lc hf i).comp fun t => ∫ u, t u ∂coin

theorem mean_smooth (h : l ≤ i) (hf : TestFn f) (m) :
    mean l (smooth i f) m = mean l f m := by
  have hc := ((splice_ct l).comp
    ((continuous_const (y := m)).prodMk continuous_id)).measurable
  have hh := (hf.comp hc).resample (put_pmp i)
  simp only [Function.comp_apply,id_eq,splice_put h] at hh
  exact hh.symm

#print axioms mean_smooth
end Rows

end Martin
end
