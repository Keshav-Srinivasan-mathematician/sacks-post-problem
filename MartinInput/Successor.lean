-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import AtomList

/-! # Exclusion at the last row

A moving parameter modifies only the last row. Its order and small-set
estimates pass through the earlier rows by product integration.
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
open ML Least Mark Cuts
variable {I : Type} [Countable I] [LinearOrder I]

def lastRel (i : I) : Set ((Tape × Mat I) × Mat I) :=
  {p | pre i p.1.2 = pre i p.2 ∧ Shift p.1.1 (row i p.1.2) (row i p.2)}

omit [Countable I] in
theorem last_closed (i : I) : IsClosed (lastRel i) := by
  unfold lastRel
  rw [setOf_and]
  exact (isClosed_eq ((pre_ct _).comp continuous_fst.snd) ((pre_ct _).comp continuous_snd)).inter
    (shift_closed.preimage ((continuous_fst.fst.prodMk ((row_ct _).comp continuous_fst.snd)).prodMk
      ((row_ct _).comp continuous_snd)))

omit [Countable I] in
theorem pre_put (i : I) (z : Mat I) (u) : pre i (put i z u) = pre i z := by
  apply pre_eq.mpr
  intro j hj
  simp [hj.ne]

omit [Countable I] in
theorem recover {i : I} (hi : ∀ j, j ≤ i) {z m : Mat I} (he : pre i m = pre i z) :
    put i z (row i m) = m := by
  apply ext
  intro j
  rcases (hi j).eq_or_lt with h|h
  · simp [h]
  · rw [row_put,if_neg h.ne]
    exact (pre_eq.mp he j h).symm

omit [Countable I] in
theorem mix_last {i : I} (hi : ∀ j, j ≤ i) (z : Mat I) (w) :
    mix i (pre i z) w = put i z (row i w) := by
  have he : row i (mix i (pre i z) w) = row i w := by
    funext n
    simp [row,mix]
  rw [← he]
  exact (recover hi (pre_mix _ _ _)).symm

omit [Countable I] in
theorem last_order {i : I} (hi : ∀ j, j ≤ i) {r m z m' z'} (hz : Regular (row i z))
    (h : ((r,m),z) ∈ lastRel i) (h' : ((r,m'),z') ∈ lastRel i)
    (hl : Before z' z) : Before m' m := by
  obtain ⟨j,hj,hb⟩ := before_iff.mp hl
  have hx := pre_eq.mp h.1
  have hx' := pre_eq.mp h'.1
  refine before_iff.mpr ⟨j,fun k hk => ?_,?_⟩
  · have hat := hk.trans_le (hi j)
    exact (hx' k hat).trans ((hj k hk).trans (hx k hat).symm)
  · rcases (hi j).eq_or_lt with hji|hji
    · subst j
      exact shift_order hz h.2 h'.2 hb
    · rw [hx' j hji,hx j hji]
      exact hb

theorem cost_four (n : ℕ) : 4 * cost (2+n) = cost n := by
  rw [cost_add,← mul_assoc]
  have h : 4 * cost 2 = 1 := by
    rw [cost,← ENNReal.inv_pow]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [h,one_mul]

omit [LinearOrder I] in
theorem put_prob (i : I) {U : Set (Mat I)} (hu : MeasurableSet U) :
    law I U = ∫⁻ z, coin {u | put i z u ∈ U} ∂law I := by
  exact ((put_pmp i).measure_preimage hu.nullMeasurableSet).symm.trans
    (Measure.prod_apply (hu.preimage (put_ct i).measurable))

theorem last_small (i : I) (r : Tape) {U : Set (Mat I)} (hu : IsOpen U) :
    law I {m | ∀ z, ((r,m),z) ∈ lastRel i → z ∈ U} ≤ 4 * law I U := by
  let S := {m | ∀ z, ((r,m),z) ∈ lastRel i → z ∈ U}
  have hs : IsOpen S := by
    have hc : Continuous (fun q : Mat I × Mat I => ((r,q.1),q.2)) := by fun_prop
    have hh := open_forall (((last_closed i).isOpen_compl.preimage hc).union
      (hu.preimage continuous_snd))
    simpa only [S,mem_union,mem_preimage,mem_compl_iff,or_iff_not_imp_left,not_not] using hh
  rw [put_prob i hs.measurableSet,put_prob i hu.measurableSet,
    ← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono
  intro z
  have hm : MeasurableSet {v | put i z v ∈ U} :=
    hu.measurableSet.preimage ((put_ct i).comp (continuous_const.prodMk continuous_id)).measurable
  apply le_trans _ (shift_bound r hm)
  apply measure_mono
  intro u h v hv
  apply h (put i z v)
  exact ⟨(pre_put i z u).trans (pre_put i z v).symm,by simpa using hv⟩

def lastChange {i : I} (hi : ∀ j, j ≤ i) : Change (Pos I) where
  R := lastRel i
  regular := {m | Regular (row i m)}
  closed := last_closed _
  full := by
    change ∀ᵐ m ∂law I, Regular (row i m)
    exact (row_pmp i).quasiMeasurePreserving.ae (p := Regular) regular_ae
  order := by
    intro r m z _ hz h m' z' h' hl
    exact last_order hi hz h h' hl
  small := fun n => ⟨2+n,fun r _ hu hh => (last_small i r hu).trans
    ((mul_le_mul_of_nonneg_left hh bot_le).trans (cost_four n).le)⟩

theorem last_diffuse {i : I} (hi : ∀ j, j ≤ i) {f : Mat I → Tape} (hf : Measurable f) :
    (lastChange hi).Diffuses f {m | Thin f i m} := by
  filter_upwards [(row_pmp i).quasiMeasurePreserving.ae (p := Regular) regular_ae] with z hz
  intro y
  let B := {u | f (put i z u) = y}
  have hb : MeasurableSet B :=
    (hf.comp ((put_ct i).comp (continuous_const.prodMk continuous_id)).measurable)
      (measurableSet_singleton y)
  by_cases h0 : coin B = 0
  · filter_upwards [shift_diffuse hz hb h0] with r hr
    intro m hm h hm' he
    change ((r,m),z) ∈ lastRel i at h
    apply hr _ hm h.2
    change f (put i z (row i m)) = y
    rw [recover hi h.1,he]
  · filter_upwards with r
    intro m _ h hm he
    change ((r,m),z) ∈ lastRel i at h
    apply h0
    rw [← (row_pmp i).measure_preimage hb.nullMeasurableSet]
    change Thin f i m at hm
    unfold Thin at hm
    rw [h.1,he] at hm
    simp_rw [mix_last hi] at hm
    exact hm

variable [WellFoundedLT I] {A : Field}

theorem safe_last {i : I} (hi : ∀ j, j ≤ i) (hk : Safe (Iio i) A)
    (hA : Invariant A) (hs : Stable A) (hc : Small A) (ha : BorelField A) : Safe I A :=
  fun _ hf => borel_change_excludes hA hs hc ha hf (thin_on_cone i hk hf) (last_diffuse hi hf)

theorem safe_empty [IsEmpty I] (ha : Avoids A) : Safe I A := by
  intro f _
  let z : Mat I := fun _ => false
  apply (ha (f z)).mono
  intro x hx m _
  have h : m = z := ext fun i => isEmptyElim i
  rwa [h]

#print axioms safe_last

end Rows

end Martin
end
