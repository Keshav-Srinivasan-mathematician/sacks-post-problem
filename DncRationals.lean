import DncReference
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

/-! Explicit statements of the name and estimation lemmas with
mathlib reducibility. Rational codes are triples (u,v,w) denoting
(u-v)/(w+1). This allows negative estimates as well. -/

abbrev Frac := ℕ × ℕ × ℕ
def asReal (a : Frac) := ((a.1:ℝ) - a.2.1) / ((a.2.2:ℝ) + 1)
def largeRatio (a : Frac) := 98 * (a.2.2 + 1) + 100 * a.2.1 < 100 * a.1

theorem largeRatio_iff (a : Frac) : largeRatio a ↔ 98/100 < asReal a := by
  rw [asReal,lt_div_iff₀ (by positivity)]
  have he : largeRatio a ↔
      (98:ℝ) * (a.2.2 + 1) + 100 * a.2.1 < 100 * a.1 := by
    unfold largeRatio
    norm_cast
  rw [he]
  constructor <;> intro h <;> linarith

def ComputesName (p : Cube) (x : Tape) :=
  ∃ d : ℕ → ℕ, natOracle d ≤ᵀ oracle x ∧ ∀ k r,
    |asReal (parse Frac (d (Nat.pair k r))) - (p k:ℝ)| ≤ rad r

def Estimates (p : Cube) (f : Tape → Tape) (x : Tape) :=
  ∃ d : ℕ → ℕ, natOracle d ≤ᵀ oracle x ∧ ∀ j,
    |asReal (parse Frac (d j)) - rho p f (parse Test j)| ≤ 1/100

theorem tab_reduces {v : ℕ → Tape → ℕ} (hv : Tab v) (x : Tape) :
    natOracle (fun i => v i x) ≤ᵀ oracle x := by
  have h : Query fun a : ℕ × ℕ => fun x => v a.1 x = a.2 :=
    ((hv.pre Primrec.fst).pair (Tab.pure Primrec.snd)).query
      (r := fun d => d.1 = d.2) (by fun_prop)
  obtain ⟨g,hg,hs,ht⟩ := search_program h.search
  have he : g x = natOracle (fun i => v i x) := by
    funext i
    have hd := ht x i (v i x) rfl
    have hh := Part.get_mem hd
    have he' : v i x = (g x i).get hd := hs x i _ hh
    exact Part.eq_some_iff.mpr (show v i x ∈ g x i by rw [he']; exact hh)
  rw [← he]
  exact hg.run x

variable {p : Cube} {f : Tape → Tape} {L : ℕ} {H : Tape}

theorem Names.computes (h : Names p L H) : ComputesName p H := by
  obtain ⟨v,hv,he⟩ := estimate_q L (k := fun n => (Nat.unpair n).1)
    (r := fun n => (Nat.unpair n).2) (by fun_prop) (by fun_prop)
  have ht := hv.map (g := fun a => encode (a.1,0,a.2)) (by fun_prop)
  refine ⟨_,tab_reduces ht H,fun k r => ?_⟩
  rw [parse_enc]
  have h₁ := he (Nat.pair k r) H
  simp only [Nat.unpair_pair] at h₁
  simpa [asReal,value] using (show |value (v (Nat.pair k r) H) - (p k:ℝ)| ≤ rad r by
    rw [h₁]; exact h k r)

theorem computes_ae (p : Cube) : ∀ᵐ x ∂law p, ComputesName p x := by
  filter_upwards [names_ae p] with x hx
  obtain ⟨L,hL⟩ := hx
  exact hL.computes

theorem Estimates.canTest (h : Estimates p f H) : CanTest p f H := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨i,hi⟩ := standard.at_oracle hd
  have hr := standard.search (n := fun a : Test × ℕ => encode a.1)
    (Primrec.const i) (by fun_prop) Primrec.snd
  have hq : Check fun a : Test × ℕ => largeRatio (parse Frac a.2) := by
    have hq' : Check largeRatio := by unfold largeRatio; fun_prop
    exact hq'.comp ((parse_pr Frac).comp Primrec.snd)
  refine ⟨_,(hr.and (Query.pure hq).search).ex,?_,?_⟩
  · intro u hu
    have h₁ := he (encode u)
    rw [parse_enc] at h₁
    refine ⟨d (encode u),?_,(largeRatio_iff _).mpr (by dsimp only; linarith [(abs_le.mp h₁).1])⟩
    rw [hi]; exact Part.mem_some _
  · rintro u ⟨m,hm,hq'⟩
    have h₁ := he (encode u)
    rw [parse_enc] at h₁
    rw [hi] at hm
    have h₂ : m = d (encode u) := Part.mem_some_iff.mp hm
    have h₃ := (largeRatio_iff (parse Frac m)).mp hq'
    rw [h₂] at h₃
    linarith [(abs_le.mp h₁).2]

theorem lemma_6_2 (hf : Measurable f) (hi : Global f) (h : Estimates p f H) :
    0 < (law p).real {x | degree (augmented f x) ≤ degree (join H x)} := by
  obtain ⟨D⟩ := translate p hf hi
  exact D.reconstruction hf h.canTest

theorem lemma_7_1 {Φ : Numbering} {B : Tape} (hp : Majorant Φ B p) (hf : Measurable f)
    (hi : Global f) (hl : ∀ᵐ x ∂law p, x ∉ low f) :
    ∃ H, ComputesName p H ∧ ¬ Estimates p f H := by
  obtain ⟨D⟩ := translate p hf hi
  obtain ⟨H,L,hL,hn⟩ := hard_name hp D hf hl
  exact ⟨H,hL.computes,fun h => hn h.canTest⟩

end FourDNC
end
