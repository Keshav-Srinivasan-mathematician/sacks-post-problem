import DncVote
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

/-! Positive measure reconstruction (Lemma 6.2). -/

variable {p : Cube} {f : Tape → Tape} {H : Tape}

namespace Translator
variable (D : Translator p f) {Z : ℕ → Plan}

theorem few_bad (hf : Measurable f) (hz : D.Reliable Z) (n : ℕ) :
    (law p).real (D.danger Z n) < 31/1000 := by
  have sub : joint f (D.exam n 0 (Z n)) ⊆ joint f (checkTable (Z n).1 (Z n).2) :=
    fun _ h => (D.pass_iff.mp h).1
  have h := (hz n 0 (width_pos n)).trans_le (measureReal_mono (μ := law p) sub)
  apply (measureReal_union_le _ _).trans_lt
  rw [measureReal_compl (meas_joint hf _),measureReal_univ_eq_one]
  linarith [D.small]

theorem many_wins (hf : Measurable f) (hz : D.Reliable Z) (n : ℕ) :
    MeasurableSet (covered (D.wins Z n)) ∧
    88/100 ≤ (law p).real (covered (D.wins Z n)) := by
  apply coverage (width_pos _)
  · intro i
    exact (meas_joint hf _).preimage (row_mp p i.val).measurable
  · calc
      _ = ∑ _i : Fin (width n), (97/100:ℝ) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        unfold wins
        rw [(row_mp p i.val).measureReal_preimage (meas_joint hf _).nullMeasurableSet]
        exact (hz n i.val i.isLt).le

include D in
theorem reconstruction (hf : Measurable f) (h : CanTest p f H) :
    0 < (law p).real {x | degree (augmented f x) ≤ degree (join H x)} := by
  obtain ⟨v,Z,hv,hz,h₁⟩ := D.select_plan hf h
  have hm (n : ℕ) : MeasurableSet (D.danger Z n) :=
    D.meas.compl.union (meas_joint hf _).compl
  have he := sample_small p hm
  have ht := infinitely_many (μ := law p) (fun n => (D.many_wins hf h₁ n).1)
    (fun n => (D.many_wins hf h₁ n).2)
  have sub : {x | ∀ k, ∃ n ≥ k, x ∈ covered (D.wins Z n)} ⊆
      D.Kᶜ ∪ deviationSet p (D.danger Z) ∪ {x | degree (augmented f x) ≤ degree (join H x)} := by
    intro x hx
    by_cases hk : x ∈ D.K
    · by_cases hd : x ∈ deviationSet p (D.danger Z)
      · exact Or.inl (Or.inr hd)
      · refine Or.inr (join_le.mpr ⟨Oracle.le_iff.mpr (right_join _ _),?_⟩)
        exact D.recover hv hz hk (fun n => rare hd n (D.few_bad hf h₁ n)) hx
    · exact Or.inl (Or.inl hk)
  have hh := ht.trans ((measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)))
  linarith [D.small]

end Translator

end FourDNC
end
