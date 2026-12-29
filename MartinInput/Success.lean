-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import BestResponse

/-! # Cofinal successful predictions

On a suitable sample, the decoder works on the current minimum.
Stability makes the possible output tapes almost surely countable.
The large conditional probability obtained for a single tape gives
simultaneous confidence in every bit of that tape.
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
namespace Survey
open ML Least Rows
attribute [local instance] ctClopen
variable {I : Type} [LinearOrder I] [Countable I] [WellFoundedLT I]

variable (S : Survey (Mat I))

def state (t : Tape) : State (Mat I) := (even t,S.C.param t)

def Success (f : Tape → Tape) (d : Advice) (t : Tape) : Prop :=
  t ∈ S.C.domain ∧ S.state t ∈ S.solutions (law I) ∧
  Good (law I) t (Mark.seed (Pos I) (even t)) ∧
  ∃ y, degree y = degree (f t) ∧ S.predicts d (S.state t) (Mark.seed (Pos I) (even t)) y

theorem success_meas {f} (hf : Measurable f) (d) :
    MeasurableSet {t | S.Success f d t} := by
  let m := fun t => Mark.seed (Pos I) (even t)
  have hm : Measurable m := (pick_meas Mark.core_closed).comp even_ct.measurable
  have hs : Measurable S.state := even_ct.measurable.prodMk S.C.param_meas
  unfold Success
  rw [setOf_and,setOf_and,setOf_and]
  refine S.C.domain_closed.measurableSet.inter (((S.closed _).measurableSet.preimage hs).inter
    (((good_meas _).preimage (measurable_id.prodMk hm)).inter ?_))
  let D := fun n => {t | degree (readTape n (f t)) = degree (f t) ∧
    S.predicts d (S.state t) (m t) (readTape n (f t))}
  have hD : ∀ n, MeasurableSet (D n) := by
    intro n
    have hr := (read_meas n).comp hf
    unfold D
    rw [setOf_and]
    refine (eq_meas hr hf).inter ?_
    have hh : Measurable (fun t => ((S.state t,m t),readTape n (f t))) :=
      (hs.prodMk hm).prodMk hr
    have h' := (S.predicts_meas d).preimage hh
    simp only [Set.preimage_setOf_eq] at h'
    exact h'
  convert MeasurableSet.iUnion hD using 1
  ext t
  simp only [mem_setOf_eq,mem_iUnion,D]
  constructor
  · rintro ⟨y,hy,hr⟩
    obtain ⟨n,hn⟩ := read_iff.mpr hy.le
    exact ⟨n,by rw [hn]; exact ⟨hy,hr⟩⟩
  · exact fun ⟨n,h⟩ => ⟨_,h⟩

def Decodes (f : Tape → Tape) := Cone fun t =>
  Good (law I) t (Mark.seed (Pos I) (even t)) →
  ∃ k, (S.R k).Reads (t,Mark.seed (Pos I) (even t)) (f t)

theorem success_cofinal {f} (hf : Measurable f) (hi : Invariant (Output f))
    (hs : Stable (Output f)) (hd : S.Decodes f) : ∃ d, Cofinal (S.Success f d) := by
  obtain ⟨a,ha⟩ := hd
  apply cofinal_index
  intro v
  obtain ⟨b,⟨hv,hb⟩,hsol,hst⟩ :=
    (((Cone.up v).and (Cone.up a)).and
      ((S.protect_solution (law I)).and (S.C.stable_sample hf hi hs))).exists
  let m := Mark.seed (Pos I) b
  obtain ⟨p,hp,hg⟩ := hsol m (Mark.seed_good b)
  obtain ⟨w,hw⟩ := hst p
  let D := {y | degree y = degree w}
  have hc : D.Countable := (lower_countable w).mono (fun _ hy => le_of_eq hy)
  have h : ∀ᵐ r ∂coin, ∃ y ∈ D, ∃ k, (S.R k).Reads (S.C.sample b p r,m) y := by
    filter_upwards [hg,hw] with r hr he
    refine ⟨_,he,?_⟩
    have h' := ha _ (hb.trans (S.C.base_le b p r))
    simp only [S.C.base] at h'
    exact h' hr
  obtain ⟨d,y,hy,hy'⟩ := S.find_prediction hc h
  obtain ⟨r,hr,he⟩ := (hg.and hw).exists
  have hcp := S.C.sample_compat b p r
  have heq : S.state (S.C.sample b p r) = (b,p) := by
    rw [state,S.C.base,S.C.param_eq hcp]
  refine ⟨_,hv.trans (S.C.base_le b p r),d,⟨p,hcp⟩,?_,?_,y,Eq.trans hy he.symm,?_⟩
  · rwa [heq]
  · rwa [S.C.base]
  · rwa [heq,S.C.base]

theorem state_ct {g : Tape → Tape} (hg : Continuous g) {f d}
    (h : ∀ u, S.Success f d (g u)) : Continuous (S.state ∘ g) :=
  (even_ct.comp hg).prodMk (S.C.param_comp hg (fun u => (h u).1))

#print axioms success_cofinal
end Survey
attribute [local instance] ctClopen
theorem has_decoder {f} (hf : Measurable f) :
    ∃ (B : Gates.Board) (S : Survey (Mat B.ι)), S.Decodes f := by
  obtain ⟨B,R,h⟩ := Gates.seed_reports hf even_ct
  obtain ⟨C⟩ := has_pack (Index (Mat B.ι))
  exact ⟨B,survey C R,h.mono fun t ht hg => ht t le_rfl _ (Mark.seed_min _) hg⟩

end Estimates

end Martin
end
