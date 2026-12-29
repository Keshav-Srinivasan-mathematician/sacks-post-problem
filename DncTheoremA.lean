import DncFubini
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

/-! Theorem A. The product probability is fixed before f. The four
primitive recursive permutations and their inverses are independent
of every parameter in the theorem. -/

open scoped Classical
variable {p : Cube} {Φ : Numbering} {B : Tape} {f : Tape → Tape}

theorem exclusive {P Q : Prop} (h : P ∨ Q) (hd : P → Q → False) : Xor' P Q := by
  apply (xor_iff_not_iff _ _).mpr
  intro e
  exact h.elim (fun p => hd p (e.mp p)) (fun q => hd (e.mpr q) q)

/-- Section 9. This lower bound comes before the zero-one argument. -/
theorem positive_dnc (hp : Majorant Φ B p) (hf : Measurable f) (D : Translator p f)
    (hl : ∀ᵐ x ∂law p, x ∉ low f) :
    74/100 < (law p).real (high Φ f) := by
  have hs := light_prefixes hp D hf hl
  let E := badRead D ∪ errAll Φ p (rounded p f) ∪ high Φ f
  have he : ∀ᵐ x ∂law p, x ∈ E := by
    filter_upwards [names_ae p] with x hn
    obtain ⟨L,hL⟩ := hn
    by_contra h
    have hr : Reads (rounded p f) 1 (augmented f x) :=
      ⟨_,passes_search D,passing_reports D hf (fun hb => h (Or.inl (Or.inl hb)))⟩
    exact h (Or.inr (diagonal_search (evens_join x (f x)) hL (fun ht => h (Or.inl (Or.inr ht))) hs hr))
  have h₁ : (law p).real E = 1 :=
    (measureReal_congr (ae_eq_univ.mpr (ae_iff.mp he))).trans measureReal_univ_eq_one
  have h₂ := h₁.ge.trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith [badRead_bound D hf,err_bound hp (rounded p f)]

theorem global_result (hp : Majorant Φ B p) (hf : Measurable f) (hi : Global f) :
    (∀ᵐ x ∂law p, x ∈ low f) ∨ (∀ᵐ x ∂law p, x ∈ high Φ f) := by
  rcases low_ergodic p hf hi with h | hl
  · exact .inl h
  right
  rcases high_ergodic Φ p hf hi with h | hh
  · exact h
  obtain ⟨D⟩ := translate p hf hi
  have hz : (law p).real (high Φ f) = 0 := by
    rw [ae_iff] at hh
    simp only [not_not] at hh
    rw [measureReal_eq_zero_iff]
    exact hh
  linarith [positive_dnc hp hf D hl]

def coneSet (B : Tape) := {x | degree B ≤ degree x}
theorem meas_cone (B : Tape) : MeasurableSet (coneSet B) :=
  measurable_le measurable_const measurable_id

theorem extend_cone (hf : Measurable f) (hi : Symmetry B f) :
    ∃ g, Measurable g ∧ Global g ∧ ∀ x, degree B ≤ degree x → g x = f x := by
  let g := (coneSet B).piecewise f id
  have onC (x : Tape) (h : degree B ≤ degree x) : g x = f x :=
    piecewise_eq_of_mem _ _ _ h
  have off (x : Tape) (h : ¬ degree B ≤ degree x) :
      degree (augmented g x) = degree x := by
    have he : g x = x := (coneSet B).piecewise_eq_of_notMem _ _ h
    unfold augmented
    rw [he]
    exact le_antisymm (join_le.mpr ⟨le_rfl,le_rfl⟩) (below_join _ _)
  refine ⟨g,hf.piecewise (meas_cone B) measurable_id,?_,onC⟩
  intro b z x
  by_cases h : degree B ≤ degree x
  · have h' : degree B ≤ degree (x ∘ gen b z) := by rwa [gen_degree]
    unfold augmented
    rw [onC x h,onC _ h']
    exact hi x h b z
  · have h' : ¬degree B ≤ degree (x ∘ gen b z) := by rwa [gen_degree]
    rw [off x h,off _ h',gen_degree]

theorem alternatives (hp : Majorant Φ B p) (hf : Measurable f) (hi : Symmetry B f) :
    (∀ᵐ x ∂law p, degree (f x) ≤ degree x) ∨
    (∀ᵐ x ∂law p, Avoid Φ x (join x (f x))) := by
  obtain ⟨g,hg,hg',he⟩ := extend_cone hf hi
  rcases global_result hp hg hg' with h | h
  · left
    filter_upwards [hp.on_cone,h] with x hx h'
    rw [← he _ hx]
    exact h'
  · right
    filter_upwards [hp.on_cone,h] with x hx h'
    rw [← he _ hx]
    exact h'

theorem Majorant.dichotomy (hp : Majorant Φ B p) (hf : Measurable f) (hi : Symmetry B f) :
    Xor' (∀ᵐ x ∂law p, degree (f x) ≤ degree x)
         (∀ᵐ x ∂law p, Avoid Φ x (join x (f x))) := by
  apply exclusive (alternatives hp hf hi)
  intro h₀ h₁
  obtain ⟨x,hx,hy⟩ := (h₀.and h₁).exists
  exact disjoint_events Φ f x hx hy

/-- Four permutations and unbounded diagonal noncomputability. -/
theorem theoremA (Φ : Numbering) (B : Tape) :
    ∃ p : Cube, (∀ᵐ x ∂law p, degree B ≤ degree x) ∧
      ∀ f : Tape → Tape, Measurable f → Symmetry B f →
        Xor' (∀ᵐ x ∂law p, degree (f x) ≤ degree x)
             (∀ᵐ x ∂law p, ∃ d : ℕ → ℕ, natOracle d ≤ᵀ oracle (join x (f x)) ∧
                ∀ e m, m ∈ Φ.eval e x e → d e ≠ m) := by
  obtain ⟨p,hp⟩ := fixed_parameter Φ B
  exact ⟨p,hp.on_cone,fun _ hf hi => hp.dichotomy hf hi⟩

end FourDNC
end
