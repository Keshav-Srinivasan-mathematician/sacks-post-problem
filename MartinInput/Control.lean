-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Limit
import Likelihood

/-! # Probability bounds at the limit

Clopen membership is already settled after finitely many trials. Use
the finite likelihood estimates first on these sets, then pass to
opens by monotone convergence. No infinite product density is needed.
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
open ML

theorem mass_bit {X : Type} [MeasurableSpace X] (μ : Measure X) {C : Set X}
    (hc : MeasurableSet C) : μ.real C = ∫ x, bitVal (x ∈ C) ∂μ :=
  (bit_int μ (P := fun x => x ∈ C) hc).symm

theorem scale_cost (n : ℕ) : ∃ t : ℝ, 0 < t ∧ ∃ k : ℕ,
    t⁻¹ * (cost k).toReal + t * 2 ≤ (cost n).toReal := by
  have h : 0 < (cost n).toReal := ENNReal.toReal_pos (cost_pos n).ne' (cost_ne_top n)
  refine ⟨(cost n).toReal / 4,by positivity,4+n+n,?_⟩
  rw [cost_add,cost_add,ENNReal.toReal_mul,ENNReal.toReal_mul]
  rw [show (cost 4).toReal = 1/16 by norm_num [cost]]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (cost n).toReal]

theorem scaled_bound {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (p : Prop) :
    bitVal p ≤ t⁻¹ * (x * bitVal p) + t * x⁻¹ := by
  by_cases hp : p
  · simp only [bitVal,if_pos hp,mul_one]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t-x),mul_pos ht hx]
  · simp only [bitVal,if_neg hp,mul_zero,zero_add]
    positivity

namespace Trials
variable {I : Type} [Countable I] [LinearOrder I] (A : Trials I)

theorem settled {C : Set (Mat I)} (hc : IsClopen C) :
    ∃ n, ∀ r z, A.F r z ∈ C ↔ A.run r n z ∈ C := by
  letI : Nonempty I := ⟨A.c 0⟩
  obtain ⟨s,hs⟩ := finite_rows (bit_lc (P := fun m => m ∈ C) hc)
  obtain ⟨k,hk⟩ := s.exists_le
  obtain ⟨n,hn⟩ := A.covers k
  refine ⟨n,fun r z => ?_⟩
  have h := hs (A.F r z) (A.run r n z) (fun j hj => A.F_row r z ((hk j hj).trans_lt hn))
  by_cases hx : A.F r z ∈ C <;> by_cases hy : A.run r n z ∈ C <;>
    simp [bitVal,hx,hy] at h ⊢

theorem F_pmp :
    MeasurePreserving (fun q : Tape × Mat I => A.F q.1 q.2) (coin.prod (law I)) (law I) := by
  have hp := A.F_meas
  haveI := isProbabilityMeasure_map (μ := coin.prod (law I)) hp.aemeasurable
  refine ⟨hp,equal_on_clopens fun C hc => ?_⟩
  obtain ⟨n,hn⟩ := A.settled hc
  have h := A.run_avg (TestFn.lc (bit_lc (P := fun m => m ∈ C) hc)) n
  rw [mass_bit _ hc.isOpen.measurableSet,integral_map hp.aemeasurable
    (TestFn.lc (bit_lc (P := fun m => m ∈ C) hc)).meas.aestronglyMeasurable]
  rw [mass_bit _ hc.isOpen.measurableSet,← h]
  exact integral_congr_ae (Eventually.of_forall fun q => congrArg bitVal (propext (hn q.1 q.2)))

theorem clopen_bound {C : Set (Mat I)} (hc : IsClopen C) (r : Tape) {t : ℝ} (ht : 0 < t) :
    (law I).real C ≤ t⁻¹ * (law I).real (A.F r ⁻¹' C) + t * 2 := by
  obtain ⟨n,hn⟩ := A.settled hc
  let f := fun m => bitVal (m ∈ C)
  have hf : TestFn f := TestFn.lc (bit_lc (P := fun m => m ∈ C) hc)
  have hg := (TestFn.lc (A.stages r n).weight).mul hf
  have hh : TestFn (fun m => (A.D r n m)⁻¹) :=
    TestFn.lc ((A.stages r n).weight.comp fun x => x⁻¹)
  have ha := (TestFn.const t⁻¹).mul hg
  have hb := (TestFn.const t).mul hh
  have h := integral_mono (μ := law I) hf.int (ha.add hb).int
    (fun m => scaled_bound (A.D_pos r n m) ht (m ∈ C))
  rw [integral_add ha.int hb.int,integral_const_mul,integral_const_mul,
    ← (A.stages r n).total hf] at h
  have he : (∫ m, f ((A.stages r n).T m) ∂law I) = (law I).real (A.F r ⁻¹' C) := by
    rw [mass_bit _ (C := A.F r ⁻¹' C)
      (hc.isOpen.measurableSet.preimage (A.F_meas.comp (measurable_const.prodMk measurable_id)))]
    exact integral_congr_ae (Eventually.of_forall fun m => congrArg bitVal (propext (hn r m).symm))
  rw [he] at h
  rw [mass_bit _ hc.isOpen.measurableSet]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((A.inverse_bound r n).trans (cap_le n)) ht.le))

theorem graph_small (n : ℕ) : ∃ k, ∀ r, ∀ U : Set (Mat I), IsOpen U → law I U ≤ cost k →
    law I {m | ∀ z, ((r,m),z) ∈ A.graph → z ∈ U} ≤ cost n := by
  obtain ⟨t,ht,k,hk⟩ := scale_cost n
  refine ⟨k,fun r U hu hs => ?_⟩
  let S := {m | ∀ z, ((r,m),z) ∈ A.graph → z ∈ U}
  have ho : IsOpen S := by
    have hc : Continuous (fun q : Mat I × Mat I => ((r,q.1),q.2)) := by fun_prop
    have hh := open_forall ((A.graph_closed.isOpen_compl.preimage hc).union
      (hu.preimage continuous_snd))
    simpa only [S,mem_union,mem_preimage,mem_compl_iff,or_iff_not_imp_left,not_not] using hh
  obtain ⟨C,hc,hm,hC⟩ := clopen_approx ho
  change law I S ≤ _
  rw [← hC]
  apply le_of_tendsto (tendsto_measure_iUnion_atTop hm)
  filter_upwards with j
  have he : A.F r ⁻¹' C j ⊆ U := fun z hz => (show A.F r z ∈ S by
    rw [← hC]; exact mem_iUnion.mpr ⟨j,hz⟩) z (A.F_hit r z)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (cost_ne_top _)).mp
  apply (A.clopen_bound (hc j) r ht).trans
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (cost_ne_top _) ((measure_mono he).trans hs)) (inv_pos.mpr ht).le)
    le_rfl) hk

def change : Mark.Change (Pos I) where
  R := A.graph
  regular := {m | Reg m}
  closed := A.graph_closed
  full := reg_ae
  order := by
    intro r m z hm hz h m' z' h' hl
    exact A.graph_order hm hz h h' hl
  small := A.graph_small

#print axioms change
#print axioms F_pmp
end Trials
end Rows

end Martin
end
