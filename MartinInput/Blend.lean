-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Weak
import Lots

/-! # Small mean square error from weak continuity

At each fork the second subtree can be chosen so late that its
correlation with the first is small for every bit under consideration.
Iteration halves the remaining mean square error, up to the chosen
tolerance.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

set_option linter.unusedSectionVars false
namespace Mixture
open Estimates Estimates.Survey Cyl
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

def avg (T : Lot) (f : ℕ → X → ℝ) : X → ℝ := fun m => T.mean fun d => f d m

def cross (μ : Measure X) (g h p : X → ℝ) :=
  ∫ x, (g x - p x) * (h x - p x) ∂μ

theorem avg_score (T : Lot) {f : ℕ → X → ℝ} (hf : ∀ d, Score (f d)) :
    Score (avg T f) := by
  have he : Measurable (avg T f) := by
    induction T with
    | leaf d => exact (hf d).meas
    | fork L R hl hr => exact (hl.add hr).div_const 2
  refine ⟨he,fun m => ?_,fun m => T.mean_bound (fun i _ => (hf i).bound m)⟩
  exact (T.mean_const 0).symm.le.trans (T.mean_le (fun i _ => (hf i).pos m))

variable {g h p : X → ℝ}

theorem cross_int (hg : Score g) (hh : Score h) (hp : Score p) :
    Integrable (fun x => (g x - p x) * (h x - p x)) μ :=
  ((hg.testFn.sub hp.testFn).mul (hh.testFn.sub hp.testFn)).int

theorem cross_one (hg : Score g) (hp : Score p) : cross μ g g p ≤ 1 := by
  refine (integral_mono (cross_int hg hg hp) (integrable_const (1:ℝ)) ?_).trans ?_
  · intro x
    change (g x - p x) * (g x - p x) ≤ 1
    nlinarith [hg.pos x,hg.bound x,hp.pos x,hp.bound x,
      mul_nonneg (hg.pos x) (hp.pos x)]
  · simp

theorem cross_half (hg : Score g) (hh : Score h) (hp : Score p) :
    cross μ (fun x => (g x + h x)/2) (fun x => (g x + h x)/2) p =
      ((cross μ g g p + cross μ h h p) + 2 * cross μ g h p) / 4 := by
  unfold cross
  rw [← integral_add' (cross_int hg hg hp) (cross_int hh hh hp),
    ← integral_const_mul,← integral_add ((cross_int hg hg hp).add (cross_int hh hh hp))
      ((cross_int hg hh hp).const_mul 2),← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring

theorem cross_right (T : Lot) (hg : Score g) (hp : Score p) {f : ℕ → X → ℝ}
    (hf : ∀ d, Score (f d)) :
    cross μ g (avg T f) p = T.mean (fun d => cross μ g (f d) p) := by
  induction T with
  | leaf d => rfl
  | fork L R hl hr =>
    rw [Lot.mean,← hl,← hr]
    change cross μ g (fun x => (avg L f x + avg R f x)/2) p = _
    unfold cross
    rw [← integral_add (cross_int hg (avg_score L hf) hp) (cross_int hg (avg_score R hf) hp),
      ← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring

theorem cross_lim (F : Forecast μ) {w : ℕ → Tape} {u} (hw : Tendsto w atTop (𝓝 u))
    (hg : Score g) (n) :
    Tendsto (fun d => cross μ g (F.e (w d) n) (F.e u n)) atTop (𝓝 0) := by
  let a := F.e u n
  have ha : Score a := F.score u n
  have hc : Continuous fun t => cross μ g (F.e t n) a := by
    let H := fun t => (∫ x, g x * F.e t n x ∂μ) - ∫ x, a x * F.e t n x ∂μ
    have hH : Continuous H := (F.weak_pair hg _).sub (F.weak_pair ha _)
    convert hH.sub (continuous_const (y := H u)) using 1
    ext t
    unfold H cross
    have hgt := fun t => (hg.testFn.mul (F.score t n).testFn).int (μ := μ)
    have hat := fun t => (ha.testFn.mul (F.score t n).testFn).int (μ := μ)
    rw [← integral_sub (hgt t) (hat t),← integral_sub (hgt u) (hat u),
      ← integral_sub ((hgt t).sub' (hat t)) ((hgt u).sub' (hat u))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [a]; ring
  have he : cross μ g (F.e u n) a = 0 := by simp [a,cross]
  exact he ▸ (hc.tendsto u).comp hw

#print axioms cross_lim
def pay (F : Forecast μ) (w : ℕ → Tape) (T : Lot) (n : ℕ) :=
  avg T fun d => F.e (w d) n

theorem pay_score (F : Forecast μ) (w T n) : Score (pay F w T n) :=
  avg_score T (fun _ => F.score _ _)

theorem small_blend (F : Forecast μ) {w : ℕ → Tape} {u} (hw : Tendsto w atTop (𝓝 u))
    (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Lot, ∀ n < l,
      cross μ (pay F w T n) (pay F w T n) (F.e u n) ≤ ε := by
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  have aux : ∀ k : ℕ, ∀ D : ℕ, ∃ T : Lot, (∀ i ∈ T.options, D ≤ i) ∧
      ∀ n < l, cross μ (pay F w T n) (pay F w T n) (F.e u n) ≤ δ + (1/2:ℝ)^k := by
    intro k
    induction k with
    | zero =>
      intro D
      refine ⟨.leaf D,by simp [Lot.options],fun n _ => ?_⟩
      rw [pow_zero]
      exact (cross_one (pay_score _ _ _ _) (F.score _ _)).trans (le_add_of_nonneg_left hd.le)
    | succ k ih =>
      intro D
      obtain ⟨L,hl,hl'⟩ := ih D
      have hlate : ∀ᶠ d in atTop, ∀ n ∈ Iio l,
          cross μ (pay F w L n) (F.e (w d) n) (F.e u n) ≤ δ :=
        (eventually_all_finite (finite_Iio l)).mpr fun n _ =>
          (cross_lim F hw (pay_score _ _ _ _) _).eventually_le_const hd
      obtain ⟨B,hB⟩ := eventually_atTop.mp hlate
      obtain ⟨R,hr,hr'⟩ := ih (max D B)
      refine ⟨.fork L R,fun i hi => ?_,fun n hn => ?_⟩
      · exact (Finset.mem_union.mp hi).elim (hl i) (fun h => (le_max_left _ _).trans (hr i h))
      have hc : cross μ (pay F w L n) (pay F w R n) (F.e u n) ≤ δ := by
        change cross μ (pay F w L n) (avg R (fun d => F.e (w d) n)) (F.e u n) ≤ δ
        rw [cross_right R (pay_score _ _ _ _) (F.score _ _) (f := fun d => F.e (w d) n)
          (fun _ => F.score _ _)]
        exact R.mean_bound fun d hd' => hB d ((le_max_right _ _).trans (hr d hd')) n hn
      let e := fun x => (pay F w L n x + pay F w R n x)/2
      change cross μ e e (F.e u n) ≤ _
      rw [show cross μ e e (F.e u n) = _ from
        cross_half (pay_score _ _ L n) (pay_score _ _ R n) (F.score u n),pow_succ]
      linarith [hl' n hn,hr' n hn]
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).eventually_le_const hd).exists
  obtain ⟨T,_,hT⟩ := aux k 0
  exact ⟨T,fun n hn => (hT n hn).trans (by change δ + (1/2:ℝ)^k ≤ ε; unfold δ at *; linarith)⟩

#print axioms small_blend

end Mixture

end Martin
end
