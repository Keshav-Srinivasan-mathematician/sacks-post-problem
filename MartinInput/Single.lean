-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Warp
import RowLaw

/-! # A single step of triangular transport

A positive, locally constant weight normalized at row i gives a
measurable map and a closed relation on matrices. The cut used at i
is determined by a finite observation of strictly earlier rows.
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
open Cuts Least
variable {I : Type} [LinearOrder I] {i u : I} {d : Mat I → ℝ}

structure Single (i : I) (d : Mat I → ℝ) : Prop where
  weight : IsLocallyConstant d
  pos : ∀ m, 0 < d m
  past : ∀ ⦃m z⦄, (∀ j ≤ i, row j m = row j z) → d m = d z
  norm : ∀ m, smooth i d m = 1

namespace Single
variable (S : Single i d)


theorem law_ext {P Q : RowLaw} (he : P.d = Q.d) : P = Q := by cases P; cases Q; congr

def kernel (m : Mat I) : RowLaw where
  d := fun x => d (put i m x)
  cont := S.weight.continuous.comp ((put_ct _).comp (continuous_const.prodMk continuous_id))
  pos := fun _ => S.pos _
  total := S.norm _

theorem kernel_lc : IsLocallyConstant S.kernel := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro m
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (put_lc S.weight i) m] with z hz
  exact law_ext hz

theorem kernel_past : Past i S.kernel := by
  intro m z he
  apply law_ext
  funext v
  apply S.past
  intro j hj
  rw [row_put,row_put]
  split
  · rfl
  next h => exact pre_eq.mp he j (lt_of_le_of_ne hj h)

def forward (z : Mat I) := put i z ((S.kernel z).send (row i z))

def chart : Set (Mat I × Mat I) :=
  {p | put i p.2 (row i p.1) = p.1 ∧
    cut (S.kernel p.2).prob (row i p.1) = cut coin (row i p.2)}

theorem chart_closed : IsClosed S.chart := by
  have hk : Continuous (fun p : Mat I × Mat I => cut (S.kernel p.2).prob (row i p.1)) :=
    lc_cont (f := fun P : RowLaw => fun p : Mat I × Mat I => cut P.prob (row i p.1))
      (S.kernel_lc.comp_continuous continuous_snd)
      (fun P => (cut_ct P.prob).comp ((row_ct i).comp continuous_fst))
  unfold chart
  rw [setOf_and]
  exact (isClosed_eq ((put_ct _).comp
    (continuous_snd.prodMk ((row_ct i).comp continuous_fst))) continuous_fst).inter
    (isClosed_eq hk ((cut_ct coin).comp ((row_ct i).comp continuous_snd)))

variable {m z m' z' : Mat I}

theorem chart_hit (z) : (S.forward z,z) ∈ S.chart := by
  change put i z (row i (S.forward z)) = S.forward z ∧
    cut (S.kernel z).prob (row i (S.forward z)) = _
  simp [forward,RowLaw.send_cut]

theorem chart_other (h : (m,z) ∈ S.chart) {j : I} (hj : j ≠ i) : row j m = row j z := by
  have he : put i z (row i m) = m := h.1
  exact (congrArg (row j) he).symm.trans (by simp [hj])

theorem chart_row (hm : Reg m) (h : (m,z) ∈ S.chart) (h' : (m',z') ∈ S.chart)
    (he : pre i z' = pre i z) (hi : row i z' = row i z) :
    row i m' = row i m := by
  have h₁ : cut (S.kernel z).prob (row i m) = cut coin (row i z) := h.2
  have h₂ : cut (S.kernel z').prob (row i m') = cut coin (row i z') := h'.2
  rw [S.kernel_past he,hi] at h₂
  exact (S.kernel z).unique (hm i) (h₂.trans h₁.symm)

theorem chart_unique (hm : Reg m) (h : (m,z) ∈ S.chart) (h' : (m',z) ∈ S.chart) : m' = m := by
  apply ext
  intro j
  by_cases hj : j = i
  · subst j
    exact S.chart_row hm h h' rfl rfl
  · exact (S.chart_other h' hj).trans (S.chart_other h hj).symm

theorem chart_strict (hm : Reg m) (hz : Reg z) (h : (m,z) ∈ S.chart) (h' : (m',z') ∈ S.chart)
    {j : I} (he : pre j z' = pre j z) (hb : Before (row j z') (row j z)) :
    pre j m' = pre j m ∧ Before (row j m') (row j m) := by
  have hj := pre_eq.mp he
  refine ⟨pre_eq.mpr fun k hk => ?_,?_⟩
  · by_cases ha : k = i
    · subst k
      exact S.chart_row hm h h' (pre_sub hk.le he) (hj _ hk)
    · rw [S.chart_other h' ha,S.chart_other h ha,hj k hk]
  · by_cases ha : j = i
    · subst j
      have h₁ : cut (S.kernel z).prob (row i m) = cut coin (row i z) := h.2
      have h₂ : cut (S.kernel z').prob (row i m') = cut coin (row i z') := h'.2
      rw [S.kernel_past he] at h₂
      apply before_of_cut_lt (μ := (S.kernel z).prob)
      rw [h₁,h₂]
      exact regular_strict (hz i) hb
    · rwa [S.chart_other h' ha,S.chart_other h ha]

theorem forward_adapted {k : I} (he : pre k z = pre k z') :
    pre k (S.forward z) = pre k (S.forward z') := by
  apply pre_eq.mpr
  intro j hj
  unfold forward
  rw [row_put,row_put]
  split
  next h =>
    subst j
    rw [S.kernel_past (pre_sub hj.le he),pre_eq.mp he i hj]
  · exact pre_eq.mp he j hj

variable [Countable I]

theorem forward_meas : Measurable S.forward :=
  (put_ct i).measurable.comp (measurable_id.prodMk
    (lc_meas (f := fun P : RowLaw => fun z => P.send (row i z)) S.kernel_lc
      fun P => P.send_meas.comp (row_ct i).measurable))

theorem forward_smooth {g : Mat I → ℝ} (hg : TestFn g) :
    smooth i (fun z => g (S.forward z)) = smooth i (fun m => d m * g m) := by
  funext m
  have he : ∀ a, S.kernel (put i m a) = S.kernel m :=
    fun a => S.kernel_past (pre_put i m a)
  simp only [smooth,forward,he,row_put,if_true,put_put]
  exact (S.kernel m).send_avg
    (hg.comp ((put_ct _).comp (continuous_const.prodMk continuous_id)).measurable)

def build (h : i < u) : Warp i u d where
  le := h.le
  R := S.chart
  T := S.forward
  closed := S.chart_closed
  meas := S.forward_meas
  hit := S.chart_hit
  fixed := by
    rintro m z he j (hj|hj)
    · exact S.chart_other he hj.ne
    · exact S.chart_other he (h.trans_le hj).ne'
  adapted := by intro _ _ _ he; exact S.forward_adapted he
  unique := by intro _ _ _ hm _ he he'; exact S.chart_unique hm he he'
  strict := by intro _ _ _ _ hm hz he he' _ hj hl; exact S.chart_strict hm hz he he' hj hl
  weight := S.weight
  past := fun _ _ he => S.past fun j hj => pre_eq.mp he j (hj.trans_lt h)
  test := by
    intro k hk g hg x
    rw [← mean_smooth hk (hg.comp S.forward_meas),S.forward_smooth hg,
      mean_smooth hk ((TestFn.lc S.weight).mul hg)]

#print axioms build
end Single
end Rows

end Martin
end
