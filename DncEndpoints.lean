import DncChanges
import DncCone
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

/-! Corollary 11.2 and the finite-level endpoint results. The tower
length and the relative indices can all vary with the input. -/

variable {B : Tape} {f : Tape → Tape}

def Subcone (B : Tape) (P : Tape → Prop) :=
  ∃ C, degree B ≤ degree C ∧ ∀ x, degree C ≤ degree x → P x

theorem OnCone.subcone {P : Tape → Prop} (h : OnCone P) (B : Tape) : Subcone B P := by
  obtain ⟨C,hC⟩ := h
  exact ⟨join B C,below_join _ _,fun x hx => hC x (join_le.mp hx).2⟩

theorem Subcone.anywhere {P : Tape → Prop} (h : Subcone B P) : OnCone P :=
  h.elim fun C hc => ⟨C,hc.2⟩

theorem corollary_11_2 (hf : Measurable f) (hi : InvariantOn B (augmented f))
    (hl : OnCone (fun x => ¬degree (f x) ≤ degree x)) :
    Subcone B (fun x => ∀ z, FiniteREA x z → degree (join x (f x)) ≤ degree z →
      degree (jump x) ≤ degree z) := by
  apply OnCone.subcone
  exact (cone_high standard hf hi hl).mono (fun _ h _ => finite_rea_pointwise (f := f) h)

theorem finite_endpoint (hf : Measurable f) (hi : InvariantOn B (augmented f))
    (h : ∀ x, degree B ≤ degree x → degree x ≤ degree (f x) ∧
      degree (f x) ≤ degree (jump x) ∧ FiniteREA x (f x)) :
    Xor' (Subcone B (fun x => degree (f x) = degree x))
         (Subcone B (fun x => degree (f x) = degree (jump x))) := by
  apply exclusive
  · rcases on_cone_alternatives standard hf hi with h₀ | h₁
    · left
      apply OnCone.subcone
      exact (h₀.and (OnCone.above B)).mono fun x a => le_antisymm a.1 (h x a.2).1
    · right
      apply OnCone.subcone
      refine (h₁.and (OnCone.above B)).mono fun x a => ?_
      obtain ⟨hl,hu,he⟩ := h x a.2
      exact le_antisymm hu (finite_rea_complete he (a.1.up (join_collapse hl).le))
  · intro hl hu
    obtain ⟨x,hx,hx'⟩ := (hl.anywhere.and hu.anywhere).nonempty
    exact (Oracle.strict x).ne (hx.symm.trans hx')

theorem finite_no_middle (hf : Measurable f) (hi : InvariantOn B (augmented f)) :
    ¬ ∀ x, degree B ≤ degree x → degree x < degree (f x) ∧
      degree (f x) < degree (jump x) ∧ FiniteREA x (f x) := by
  intro h
  obtain ⟨C,hC,h'⟩ := corollary_11_2 hf hi ⟨B,fun x hx => (h x hx).1.not_ge⟩
  obtain ⟨hl,hu,he⟩ := h C hC
  exact hu.not_ge (h' C le_rfl _ he (join_collapse hl.le).le)

theorem nce_no_middle (hf : Measurable f) (hi : InvariantOn B (augmented f)) :
    ¬ ∀ x, degree B ≤ degree x → degree x < degree (f x) ∧ degree (f x) < degree (jump x) ∧
      ∃ (n : ℕ) (a : Tape), NCE n x a ∧ degree (f x) = degree (join x a) := by
  intro h
  refine finite_no_middle hf hi (fun x hx => ?_)
  obtain ⟨hl,hu,_,_,ha,he⟩ := h x hx
  exact ⟨hl,hu,nce_finite_rea ha he⟩

end FourDNC
end
