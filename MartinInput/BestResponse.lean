-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Equilibrium

/-! # A compact choice preserving the random minimum

The parameter is chosen after the mark, but the family of admissible
parameters is fixed in advance. This lets us use the compact basis
lemma before drawing the random tape.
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
namespace Estimates
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

attribute [local instance] ctClopen

namespace Survey
open ML
variable (S : Survey X) (μ : Measure X) [IsProbabilityMeasure μ]

theorem protect_solution :
    Cone fun b => ∀ m, Good μ b m → ∃ p, (b,p) ∈ S.solutions μ ∧
      ∀ᵐ r ∂coin, Good μ (S.C.sample b p r) m := by
  obtain ⟨e,he,hs⟩ := box_names (Index X)
  let K := {q : Tape × Tape | (q.1,e q.2) ∈ S.solutions μ}
  have hk : IsClosed K := (S.closed μ).preimage (continuous_fst.prodMk (he.comp continuous_snd))
  obtain ⟨a,ha⟩ := good_after_join μ
  apply ((ML.basis μ hk).and ((Cone.up a).and (S.C.sample_bound he))).mono
  rintro b ⟨h,hb,hc⟩ m hm
  obtain ⟨p,hp⟩ := S.has_solution μ b
  obtain ⟨c,rfl⟩ := hs p
  obtain ⟨d,hd,hg⟩ := h m hm ⟨c,hp⟩
  refine ⟨e d,hd,?_⟩
  filter_upwards [ha _ (hb.trans (left b d)) _ hg,clean_ae (e d)] with r hr hr'
  exact ML.mono hr (hc d r hr')

theorem reads_meas {Y : Type} [MeasurableSpace Y] {f : Y → Tape}
    (hf : Measurable f) (m : X) (k : ℕ) (y : Tape) :
    MeasurableSet {u | (S.R k).Reads (f u,m) y} := by
  unfold Report.Reads
  rw [setOf_forall]
  exact MeasurableSet.iInter fun n =>
    ((S.R k).opens n (y n)).measurableSet.preimage (hf.prodMk measurable_const)

theorem find_prediction {b p m} {D : Set Tape} (hc : D.Countable)
    (h : ∀ᵐ r ∂coin, ∃ y ∈ D, ∃ k, (S.R k).Reads (S.C.sample b p r,m) y) :
    ∃ d, ∃ y ∈ D, S.predicts d (b,p) m y := by
  have hex : ∃ y ∈ D, ∃ k, coin {r | (S.R k).Reads (S.C.sample b p r,m) y} ≠ 0 := by
    by_contra! hn
    have hbad : ∀ᵐ r ∂coin, ∀ y ∈ D, ∀ k, ¬(S.R k).Reads (S.C.sample b p r,m) y := by
      apply (ae_ball_iff hc).mpr
      intro y hy
      apply ae_all_iff.mpr
      intro k
      simpa only [ae_iff,not_not] using hn y hy k
    obtain ⟨r,⟨y,hy,k,hk⟩,hr⟩ := (h.and hbad).exists
    exact hr y hy k hk
  obtain ⟨y,hy,k,hk⟩ := hex
  have hm : Measurable (S.C.sample b p) :=
    S.C.sample_meas measurable_const measurable_const measurable_id
  obtain ⟨H,hH⟩ := share_large (S.reads_meas hm m k y) hk
    (show 0 < (7/8:ℝ) by norm_num) (by norm_num)
  exact ⟨(k,H),y,hy,S.predicts_of_share hH⟩

#print axioms protect_solution
end Survey
end Estimates

end Martin
end
