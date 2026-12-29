import DncSlices
open MeasureTheory Set TopologicalSpace
open Filter hiding join
open SacksChecks SacksChecks.Effective SacksChecks.Effective.Oracle
open Encodable
open scoped Computability Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace FourDNC

/-! Lemma 7.1. The independent oracle is eliminated one program at a
time. No measurability of a choice of estimating programs is needed. -/

variable {p : Cube} {Φ : Numbering} {B x y : Tape} {L : ℕ}

theorem fixed_machine (hp : Majorant Φ B p) (hx : Names p L x)
    {F : O → O} (hf : effective F)
    (hs : 0 < (law p).real {H | F (given (join H x)) = given y}) :
    degree y ≤ degree x := by
  let V := {H | F (given (join H x)) = given y}
  have hm : MeasurableSet V := by
    have h : V = ⋂ j, {H | F (given (join H x)) j = some (y j)} := by
      ext H
      exact ⟨fun a => mem_iInter.mpr (fun j => congrFun a j),fun a => funext (mem_iInter.mp a)⟩
    rw [h]
    exact MeasurableSet.iInter fun j => (positive_open hf (j,y j)).measurableSet.preimage
      (measurable_join measurable_id measurable_const)
  obtain ⟨C,hC⟩ := majority_clopen p hm hs
  have hsearch : Search fun d : Atom => fun z => F (given z) d.1 = some d.2 :=
    ⟨_,hf,fun _ _ => Iff.rfl⟩
  obtain ⟨u,hu,he,mono⟩ := search_stages hsearch
  obtain ⟨t,ht,htest⟩ := slice_search hp L C hu
  apply Oracle.le_iff.mpr
  apply ht.ex.reduces
  intro j b
  let E := fun m => event C ∩ {H | yes (given (join H x)) (u ((j,b),m))}
  constructor
  · rintro ⟨m,ht'⟩
    by_contra hne
    have sub : E m ⊆ event C \ V := by
      rintro H ⟨hc,h⟩
      refine ⟨hc,fun hV => hne ?_⟩
      have h₁ : F (given (join H x)) j = some b := (he (j,b) _).mpr ⟨m,h⟩
      rw [show F (given (join H x)) = given y from hV,given] at h₁
      exact Option.some.inj h₁
    have h₁ := ((htest ((j,b),m) x hx).mp ht').trans_le (measureReal_mono sub)
    linarith [measureReal_inter_add_diff (μ := law p) (s := event C) hm]
  · rintro rfl
    have mon : Monotone E :=
      fun m n h H hH => ⟨hH.1,mono _ _ _ _ h hH.2⟩
    have sub : event C ∩ V ⊆ ⋃ m,E m := by
      rintro H ⟨hc,hH⟩
      have ha : F (given (join H x)) j = some (y j) := congrFun hH j
      obtain ⟨m,hm'⟩ := (he (j,y j) _).mp ha
      exact mem_iUnion.mpr ⟨m,hc,hm'⟩
    have h := hC.trans_le (measureReal_mono sub)
    obtain ⟨m,hm'⟩ := ((increasing_limit (μ := law p) mon).eventually
      (lt_mem_nhds h)).exists
    exact ⟨m,(htest _ x hx).mpr hm'⟩

theorem ae_no_help (hp : Majorant Φ B p) (hx : Names p L x)
    (hy : ¬ degree y ≤ degree x) :
    ∀ᵐ H ∂law p, ¬ degree y ≤ degree (join H x) := by
  have hi (i : ℕ) : ∀ᵐ H ∂law p, ¬ machines i (given (join H x)) = given y := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    simp only [not_not]
    exact le_antisymm (le_of_not_gt (fun h => hy (fixed_machine hp hx (machines_eff i) h)))
      measureReal_nonneg
  filter_upwards [ae_all_iff.mpr hi] with H hH
  intro h
  obtain ⟨i,he⟩ := machines_exist (Oracle.le_iff.mp h)
  exact hH i he

theorem hard_name (hp : Majorant Φ B p) {f : Tape → Tape} (D : Translator p f)
    (hf : Measurable f) (hl : ∀ᵐ x ∂law p, x ∉ low f) :
    ∃ H L, Names p L H ∧ ¬ CanTest p f H := by
  let R := fun x H => ¬ degree (augmented f x) ≤ degree (join H x)
  have hm : MeasurableSet {a : Tape × Tape | R a.1 a.2} :=
    (measurable_le ((measurable_aug hf).comp measurable_fst)
      (measurable_join measurable_snd measurable_fst)).compl
  have h : ∀ᵐ x ∂law p, ∀ᵐ H ∂law p, R x H := by
    filter_upwards [hl,names_ae p] with x h₀ h₁
    obtain ⟨L,hL⟩ := h₁
    exact ae_no_help hp hL (fun h₂ => h₀ (join_le.mp h₂).2)
  obtain ⟨H,⟨L,hL⟩,hH⟩ := ((names_ae p).and ((Measure.ae_ae_comm (p := R) hm).mp h)).exists
  refine ⟨H,L,hL,fun htest => ?_⟩
  have hpos := D.reconstruction hf htest
  rw [ae_iff,← measureReal_eq_zero_iff] at hH
  simp only [R,not_not] at hH
  exact hpos.ne' hH

theorem light_prefixes (hp : Majorant Φ B p) {f : Tape → Tape} (D : Translator p f)
    (hf : Measurable f) (hl : ∀ᵐ x ∂law p, x ∉ low f) :
    Sparse p (rounded p f) := by
  obtain ⟨H,L,hL,h⟩ := hard_name hp D hf hl
  by_contra hh
  exact h (coarse_test (read_heavy (fun j => (round_spec p f j).1) hh hL))

end FourDNC
end
