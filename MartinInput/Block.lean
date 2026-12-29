-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Single

/-! # Transport on a finite set of active rows

Integrate the last active row out of a positive weight. Transport for
the remaining weight is available by induction. The ratio of the two
weights is then a single-row conditional law. Finitely many active rows
suffice even when the interval of row indices is infinite.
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
variable {I : Type} [LinearOrder I] {l i u : I} {s : Finset I} {d : Mat I → ℝ}

def Uses (l : I) (s : Finset I) (d : Mat I → ℝ) :=
  ∀ ⦃m z⦄, (∀ j, j < l ∨ j ∈ s → row j m = row j z) → d m = d z

theorem Uses.smooth_erase (h : Uses l s d) : Uses l (s.erase i) (smooth i d) := by
  intro m z he
  apply integral_congr_ae
  filter_upwards with x
  apply h
  intro j hj
  rw [row_put,row_put]
  split
  · rfl
  next hn => exact he j (hj.imp_right fun h' => Finset.mem_erase.mpr ⟨hn,h'⟩)

theorem Uses.early (h : Uses l s d) (hl : l ≤ i) (hi : ∀ j ∈ s, j < i) : Past i d :=
  fun _ _ he => h fun j hj => pre_eq.mp he j (hj.elim (fun h => h.trans_le hl) (hi j))

theorem uses_between (hd : IsLocallyConstant d) (hp : Past u d) (l : I) :
    ∃ s : Finset I, (∀ j ∈ s, l ≤ j ∧ j < u) ∧ Uses l s d := by
  obtain ⟨t,ht⟩ := finite_rows hd
  refine ⟨t.filter (fun j => l ≤ j ∧ j < u),fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  intro m z he
  rw [← hp.splice_eq le_rfl z m]
  apply ht
  intro j hj
  rw [row_splice]
  split
  next h => exact he j ((lt_or_ge j l).imp_right fun hl => Finset.mem_filter.mpr ⟨hj,hl,h⟩)
  · rfl

variable [Countable I]

omit [LinearOrder I] in
theorem smooth_lb (hd : IsLocallyConstant d) (hl : ∀ m, 1/2 ≤ d m) (i : I) (m) :
    1/2 ≤ smooth i d m := by
  have hg := (TestFn.lc hd).comp ((put_ct i).comp
    ((continuous_const (y := m)).prodMk continuous_id)).measurable
  have h := integral_mono (integrable_const (μ := coin) (1/2:ℝ)) hg.int (fun _ => hl _)
  simpa [smooth] using h

theorem single_ratio (hd : IsLocallyConstant d) (hl : ∀ m, 1/2 ≤ d m)
    (h : Uses l s d) (hi : l ≤ i) (hs : ∀ j ∈ s, j ≤ i) :
    Single i (fun m => d m / smooth i d m) := by
  have hpos : ∀ m, 0 < smooth i d m := fun m =>
    lt_of_lt_of_le (by norm_num) (smooth_lb hd hl i m)
  have hp : Past i (smooth i d) := h.smooth_erase.early hi (fun j hj =>
    lt_of_le_of_ne (hs j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1)
  refine ⟨hd.div (smooth_lc i hd),fun m =>
    div_pos (lt_of_lt_of_le (by norm_num) (hl m)) (hpos m),?_,?_⟩
  · intro m z he
    rw [h (m := m) (z := z) (fun j hj =>
      he j (hj.elim (fun h => h.le.trans hi) (hs j))),
      hp (pre_eq.mpr fun j hj => he j hj.le)]
  · intro m
    have he : ∀ v, smooth i d (put i m v) = smooth i d m :=
      fun v => hp (pre_put i m v)
    change (∫ v, d (put i m v) / smooth i d (put i m v) ∂coin) = 1
    simp_rw [he,integral_div]
    exact div_self (hpos m).ne'

theorem warp_of_uses (s : Finset I) (h : l ≤ u) (hs : ∀ j ∈ s, l ≤ j ∧ j < u)
    (hd : IsLocallyConstant d) (hl : ∀ m, 1/2 ≤ d m) (hn : ∀ m, mean l d m = 1)
    (hu : Uses l s d) : Nonempty (Warp l u d) := by
  induction s using Finset.strongInductionOn generalizing u d with
  | _ s ih =>
    by_cases ha : s.Nonempty
    · obtain ⟨i,hi,hmax⟩ := s.exists_max_image id ha
      have h₀ := hs i hi
      have h₁ : ∀ j ∈ s.erase i, l ≤ j ∧ j < i := by
        intro j hj
        obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
        exact ⟨(hs j hj').1,lt_of_le_of_ne (hmax j hj') hne⟩
      obtain ⟨V⟩ := ih (s.erase i) (Finset.erase_ssubset hi) h₀.1 h₁
        (smooth_lc i hd) (smooth_lb hd hl i)
        (fun m => (mean_smooth h₀.1 (TestFn.lc hd) m).trans (hn m)) hu.smooth_erase
      let W := (single_ratio hd hl hu h₀.1 hmax).build h₀.2
      exact ⟨V.chain W fun m => mul_div_cancel₀ _
        (ne_of_gt (lt_of_lt_of_le (by norm_num) (smooth_lb hd hl i m)))⟩
    · have hp : Past l d := hu.early le_rfl (fun j hj => (ha ⟨j,hj⟩).elim)
      have he : d = fun _ => 1 := funext fun m => (mean_eq hp m).symm.trans (hn m)
      rw [he]
      exact ⟨Warp.trivial h⟩

theorem warp_exists (h : l ≤ u) (hd : IsLocallyConstant d) (hp : Past u d)
    (hl : ∀ m, 1/2 ≤ d m) (hn : ∀ m, mean l d m = 1) : Nonempty (Warp l u d) := by
  obtain ⟨s,hs,hu⟩ := uses_between hd hp l
  exact warp_of_uses s h hs hd hl hn hu

#print axioms warp_exists
end Rows

end Martin
end
