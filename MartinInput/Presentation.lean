-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Success

/-! # Continuous families of predictions

The fixed-point construction is used only through open bit tests and
continuity of clopen integrals. The prediction at a point of the mark
space need not vary continuously with the input.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Estimates
open Least ML Rows Survey

structure Forecast {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) where
  U : ℕ → Bool → Set (Tape × X)
  opens : ∀ n a, IsOpen (U n a)
  e : Tape → ℕ → X → ℝ
  score : ∀ w n, Score (e w n)
  weak : ∀ n (D : Clopens X), Continuous (fun w => ∫ m in (D : Set X), e w n m ∂μ)
  sound : ∀ w n, ∀ᵐ m ∂μ, ∀ a, (w,m) ∈ U n a → 7/8 < agree a (e w n m)

def Forecast.Reports {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    (F : Forecast μ) (w : Tape) (m : X) (y : Tape) := ∀ n, (w,m) ∈ F.U n (y n)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
attribute [local instance] ctClopen

theorem along {S : Survey X} {μ : Measure X} [IsProbabilityMeasure μ]
    (d : Advice) {z : Tape → State X} (hc : Continuous z) (hs : ∀ w, z w ∈ S.solutions μ) :
    ∃ F : Forecast μ, ∀ w m y, S.predicts d (z w) m y → F.Reports w m y := by
  choose e he hd ha using fun w n => S.forecasts μ (hs w) (d,n)
  let U := fun n a => {q : Tape × X | (z q.1,q.2) ∈ S.high (d,n) a}
  have ho : ∀ n a, IsOpen (U n a) := fun n a => (S.high_open _ _).preimage
    ((hc.comp continuous_fst).prodMk continuous_snd)
  have hw : ∀ n (D : Clopens X), Continuous (fun w => ∫ m in (D : Set X), e w n m ∂μ) := by
    intro n D
    simp only [hd]
    exact continuous_subtype_val.comp ((continuous_apply _).comp (continuous_snd.comp hc))
  exact ⟨⟨U,ho,e,he,hw,ha⟩,fun _ _ _ h => h⟩

/-- The data needed for sparse coding. -/
def Presentation {I : Type} [Countable I] [LinearOrder I]
    (A : Tape → TuringDegree) (F : Forecast (law I)) (K : Set (Tape × Mat I)) :=
  IsClosed K ∧ Cone fun w => ∃ m,
    Minimum {z | (w,z) ∈ K} m ∧ Good (law I) w m ∧
    ∃ y, degree y = A w ∧ F.Reports w m y

theorem present {f} (hf : Measurable f) (hi : Invariant (Output f))
    (hs : Stable (Output f)) :
    ∃ (B : Gates.Board) (F : Forecast (law B.ι)) (K : Set (Tape × Mat B.ι)),
      Presentation (Output f) F K := by
  obtain ⟨B,S,hd⟩ := has_decoder hf
  obtain ⟨d,hc⟩ := S.success_cofinal hf hi hs hd
  obtain ⟨g,hg,hP,hl,he⟩ := borel_point (S.success_meas hf d) hc
  obtain ⟨F,hF⟩ := along d (S.state_ct hg hP) (fun w => (hP w).2.1)
  let K := {q : Tape × Mat B.ι | q.2 ∈ Mark.core (Pos B.ι) (even (g q.1))}
  have hk : IsClosed K := Mark.core_closed.preimage
    ((even_ct.comp (hg.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨B,F,K,hk,he.mono ?_⟩
  intro w hw
  obtain ⟨_,_,hm,y,hy,hr⟩ := hP w
  exact ⟨_,Mark.seed_min (even (g w)),ML.mono hm (hl w),y,
    hy.trans (hi hw).symm,hF w _ _ hr⟩

#print axioms present
end Estimates

end Martin
end
