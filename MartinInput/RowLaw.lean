-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import RowShift
import TestFns
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Tilting the law on a single row

Strict positivity ensures that any ambiguity of the tilted cumulative
distribution is already an ambiguity for the original fair law.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

open Cuts Least

structure RowLaw where
  d : Tape → ℝ
  cont : Continuous d
  pos : ∀ x, 0 < d x
  total : (∫ x, d x ∂coin) = 1

namespace RowLaw
variable (P : RowLaw)

def prob (P : RowLaw) := coin.withDensity (fun x => ENNReal.ofReal (P.d x))

instance : IsProbabilityMeasure P.prob where
  measure_univ := by
    rw [prob,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (compact_int P.cont)
        (Eventually.of_forall fun x => (P.pos x).le),P.total,ENNReal.ofReal_one]

instance : NoAtoms P.prob where
  measure_singleton x := withDensity_absolutelyContinuous _ _ (measure_singleton x)

theorem equiv : coin ≪ P.prob :=
  withDensity_absolutelyContinuous' (P.cont.measurable.ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_zero_iff.mpr (P.pos _))

theorem cut_eq_of_lt {x y} (hxy : Before x y) (he : cut P.prob x = cut P.prob y) :
    cut coin x = cut coin y := by
  have he' : P.prob (leftOf x) = P.prob (leftOf y) := (measureReal_eq_measureReal_iff
    (measure_ne_top _ _) (measure_ne_top _ _)).mp he
  apply measureReal_congr
  apply P.equiv.ae_eq
  exact ae_eq_of_subset_of_measure_ge (fun _ hx => Before.trans hx hxy) he'.ge
    (left_open x).measurableSet.nullMeasurableSet (measure_ne_top _ _)

theorem unique {x y} (hx : Regular x) (he : cut P.prob y = cut P.prob x) : y = x := by
  by_contra hn
  apply hn
  apply good_value coin hx.1
  rcases before_or hn with h|h
  · exact P.cut_eq_of_lt h he
  · exact (P.cut_eq_of_lt h he.symm).symm

def send (P : RowLaw) (x : Tape) : Tape := quantile P.prob (cut coin x)

theorem send_meas : Measurable P.send :=
  (quantile_meas P.prob).comp (cut_ct coin).measurable

theorem send_cut (x) : cut P.prob (P.send x) = cut coin x :=
  cut_quantile _ (cut_mem coin x)

theorem send_avg {g : Tape → ℝ} (hg : TestFn g) :
    (∫ z, g (P.send z) ∂coin) = ∫ m, P.d m * g m ∂coin := by
  apply (hg.avg (transport coin P.prob)).trans
  rw [prob,integral_withDensity_eq_integral_toReal_smul P.cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (P.pos _).le,smul_eq_mul]

#print axioms send_avg
end RowLaw

end Martin
end
