import DncTally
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

/-! Lemma 6.1. Positive and negative answers are tallied separately.
A digit is certified by two strict lower bounds. All accepted answers
are accurate, regardless of the order of responses. -/

open scoped Classical
variable {p : Cube} {f : Tape → Tape}

theorem dev_meas (p : Cube) {E : ℕ → Set Tape} (he : ∀ n, MeasurableSet (E n)) :
    MeasurableSet (deviationSet p E) :=
  MeasurableSet.iUnion fun n => measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((meas_freq (sample_meas _) (he n)).sub measurable_const))

theorem change_count {d : ℕ} (s t b : Finset (Fin d))
    (h : ∀ i, i ∉ b → (i ∈ s ↔ i ∈ t)) :
    |(s.card:ℝ) / d - (t.card:ℝ) / d| ≤ (b.card:ℝ) / d := by
  have h₁ : s ⊆ t ∪ b := by
    intro i hi
    by_cases hb : i ∈ b
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ ((h i hb).mp hi)
  have h₂ : t ⊆ s ∪ b := by
    intro i hi
    by_cases hb : i ∈ b
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ ((h i hb).mpr hi)
  have a : (s.card:ℝ) ≤ t.card + (b.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card h₁).trans (Finset.card_union_le _ _)
  have c : (t.card:ℝ) ≤ s.card + (b.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card h₂).trans (Finset.card_union_le _ _)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (Nat.cast_nonneg _)

theorem hit_mem {d : ℕ} {x : Tape} {i : Fin d} {E : Set Tape} :
    i ∈ hits (sample d) E x ↔ moveRow i.val x ∈ E := by
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]; rfl

theorem estimate_observed (D : Translator p f) {x : Tape} (hk : x ∈ D.K)
    (hmiss : x ∉ deviationSet p (fun _ => D.Kᶜ)) {u : ℕ → Test}
    (hdev : x ∉ deviationSet p (fun j => joint f (u j))) (j : ℕ) :
    |observed D j (u j) (augmented f x) - rho p f (u j)| < 3/10000 := by
  have h : |observed D j (u j) (augmented f x) -
      freq (sample (width j)) (joint f (u j)) x| ≤ freq (sample (width j)) D.Kᶜ x := by
    unfold observed freq
    apply change_count
    intro i hi
    have hm : moveRow i x ∈ D.K := by
      by_contra hc
      exact hi (hit_mem.mpr hc)
    simp only [hit_mem,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [D.works i.val x hk hm]
    rfl
  have hm := (abs_lt.mp (accurate hmiss j)).2
  have hd := accurate hdev j
  apply (abs_sub_le _ (freq (sample (width j)) (joint f (u j)) x) _).trans_lt
  unfold rho
  linarith [D.small]

def badRead (D : Translator p f) : Set Tape :=
  D.Kᶜ ∪ deviationSet p (fun _ => D.Kᶜ) ∪
    deviationSet p (fun j => joint f (parse Test j)) ∪
    deviationSet p (fun j => joint f (negative (parse Test j)))

theorem badRead_meas (D : Translator p f) (hf : Measurable f) :
    MeasurableSet (badRead D) :=
  ((D.meas.compl.union (dev_meas p (fun _ => D.meas.compl))).union
     (dev_meas p (fun _ => meas_joint hf _))).union
       (dev_meas p (fun _ => meas_joint hf _))

theorem badRead_bound (D : Translator p f) (hf : Measurable f) :
    (law p).real (badRead D) < 1/100 := by
  have h := sample_small p (E := fun _ => D.Kᶜ) (fun _ => D.meas.compl)
  have h' := sample_small p (E := fun j => joint f (parse Test j)) (fun _ => meas_joint hf _)
  have h'' := sample_small p (E := fun j => joint f (negative (parse Test j)))
    (fun _ => meas_joint hf _)
  unfold badRead
  apply (measureReal_union_le _ _).trans_lt
  apply lt_of_le_of_lt (add_le_add (measureReal_union_le _ _) le_rfl)
  apply lt_of_le_of_lt (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl)
  linarith [D.small]

theorem passing_reports (D : Translator p f) (hf : Measurable f) {x : Tape}
    (hx : x ∉ badRead D) : Reports (rounded p f) 1 (passes D) (augmented f x) := by
  simp only [badRead,Set.mem_union,mem_compl_iff,not_or,not_not] at hx
  obtain ⟨⟨⟨hk,hm⟩,hp⟩,hn⟩ := hx
  have bounds (j : ℕ) :
      |observed D j (parse Test j) (augmented f x) - rho p f (parse Test j)| < 3/10000 ∧
      |observed D j (negative (parse Test j)) (augmented f x) -
        (1-rho p f (parse Test j))| < 3/10000 := by
    rw [← rho_neg p hf]
    exact ⟨estimate_observed D hk hm (u := parse Test) hp j,
      estimate_observed D hk hm (u := fun j => negative (parse Test j)) hn j⟩
  constructor
  · intro j
    obtain ⟨ha,ha'⟩ := round_spec p f j
    obtain ⟨hb,hb'⟩ := abs_le.mp ha'
    have hc := (abs_lt.mp (bounds j).1).1
    have hd := (abs_lt.mp (bounds j).2).1
    refine ⟨rounded p f j,ha,?_,?_⟩
    · dsimp only; linarith
    · dsimp only; rw [Nat.cast_sub ha]; push_cast; linarith
  · rintro j b ⟨hb,hp',hn'⟩
    change b ≤ 1000 at hb
    dsimp only at hp' hn'
    rw [Nat.cast_sub hb] at hn'
    push_cast at hn'
    obtain ⟨ha,ha'⟩ := abs_le.mp (round_spec p f j).2
    have hc := (abs_lt.mp (bounds j).1).2
    have hd := (abs_lt.mp (bounds j).2).2
    have h₁ : (b:ℝ) < (rounded p f j:ℝ) + 2 := by linarith
    have h₂ : (rounded p f j:ℝ) < (b:ℝ) + 2 := by linarith
    have h₃ : b < rounded p f j + 2 := by exact_mod_cast h₁
    have h₄ : rounded p f j < b + 2 := by exact_mod_cast h₂
    exact ⟨hb,by unfold Near; omega⟩

theorem joint_estimation (D : Translator p f) (hf : Measurable f) :
    ∃ (G : Set Tape) (g : Family), MeasurableSet G ∧ 99/100 < (law p).real G ∧
      Program g ∧ ∀ x ∈ G, ∀ j, ∃ b, b ∈ g (augmented f x) j ∧
        b ≤ 1000 ∧ Near 1 b (rounded p f j) := by
  obtain ⟨g,hg,h₁,h₂⟩ := search_program (passes_search D)
  refine ⟨(badRead D)ᶜ,g,(badRead_meas D hf).compl,?_,hg,?_⟩
  · rw [measureReal_compl (badRead_meas D hf),measureReal_univ_eq_one]
    linarith [badRead_bound D hf]
  · intro x hx j
    have h := passing_reports D hf hx
    obtain ⟨b,hb⟩ := h.1 j
    have hdom := h₂ _ _ _ hb
    exact ⟨_,Part.get_mem hdom,h.2 j _ (h₁ _ _ _ (Part.get_mem hdom))⟩

end FourDNC
end
