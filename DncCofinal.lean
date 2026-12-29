import DncRationals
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

/-! Consequences before introducing Borel determinacy. -/

def OnCone (P : Tape → Prop) := ∃ B, ∀ x, degree B ≤ degree x → P x
def OftenAbove (P : Tape → Prop) := ∀ B, ∃ x, degree B ≤ degree x ∧ P x

theorem second_le (x y : Tape) : degree y ≤ degree (join x y) :=
  Oracle.le_iff.mpr (right_join _ _)

theorem join_collapse {x y : Tape} (h : degree x ≤ degree y) :
    degree (join x y) = degree y :=
  le_antisymm (join_le.mpr ⟨h,le_rfl⟩) (second_le _ _)

theorem joined_low (f : Tape → Tape) (x : Tape) :
    degree (augmented f x) ≤ degree x ↔ degree (f x) ≤ degree x := by
  rw [augmented,join_le,and_iff_right le_rfl]

namespace OnCone
variable {P Q : Tape → Prop}

theorem mono (h : OnCone P) (hq : ∀ x, P x → Q x) : OnCone Q := by
  obtain ⟨B,h⟩ := h
  exact ⟨B,fun x hx => hq x (h x hx)⟩

theorem and (h : OnCone P) (g : OnCone Q) : OnCone (fun x => P x ∧ Q x) := by
  obtain ⟨B,h⟩ := h
  obtain ⟨C,g⟩ := g
  exact ⟨join B C,fun x hx => ⟨h x (join_le.mp hx).1,g x (join_le.mp hx).2⟩⟩

theorem nonempty (h : OnCone P) : ∃ x, P x := by
  obtain ⟨B,h⟩ := h
  exact ⟨B,h B le_rfl⟩

theorem cofinal (h : OnCone P) : OftenAbove P := by
  obtain ⟨B,h⟩ := h
  exact fun C => ⟨join B C,second_le _ _,h _ (below_join _ _)⟩

theorem above (B : Tape) : OnCone (fun x => degree B ≤ degree x) :=
  ⟨B,fun _ h => h⟩

end OnCone

variable {B C : Tape} {f : Tape → Tape}

theorem Symmetry.raise (hi : Symmetry B f) (h : degree B ≤ degree C) : Symmetry C f :=
  fun x hx => hi x (h.trans hx)

/-- With only the four symmetries, successes are cofinal whenever
the lower alternative fails throughout a cone. -/
theorem cofinal_four (Φ : Numbering) (hf : Measurable f) (hi : Symmetry B f)
    (hl : OnCone (fun x => ¬degree (f x) ≤ degree x)) :
    OftenAbove (fun x => Avoid Φ x (join x (f x))) := by
  obtain ⟨C,hC⟩ := hl
  intro A
  let base := join A (join B C)
  obtain ⟨p,hp⟩ := fixed_parameter Φ base
  have hB : degree B ≤ degree base := (below_join _ C).trans (second_le _ _)
  rcases alternatives hp hf (hi.raise hB) with h | h
  · obtain ⟨x,hx,hx'⟩ := (hp.on_cone.and h).exists
    exact (hC x (join_le.mp (join_le.mp hx).2).2 hx').elim
  · obtain ⟨x,hx,hx'⟩ := (hp.on_cone.and h).exists
    exact ⟨x,(join_le.mp hx).1,hx'⟩

/-- The upper bound may vary with x. The universal quantifier over
relative c.e. sets is inside the almost-everywhere assertion. -/
theorem c_e_upper (Φ : Numbering) (B : Tape) :
    ∃ p, (∀ᵐ x ∂law p, degree B ≤ degree x) ∧
      ∀ f : Tape → Tape, Measurable f → Symmetry B f →
        (∀ᵐ x ∂law p, degree (f x) ≤ degree x) ∨
        (∀ᵐ x ∂law p, Avoid Φ x (augmented f x) ∧ ∀ a,
          CEIn x a → degree (f x) ≤ degree (join x a) →
          degree (jump x) ≤ degree (join x a)) := by
  obtain ⟨p,hp⟩ := fixed_parameter Φ B
  refine ⟨p,hp.on_cone,fun f hf hi => ?_⟩
  rcases alternatives hp hf hi with h | h
  · exact .inl h
  · exact .inr (h.mono fun _ hx => ⟨hx,fun _ => pointwise (f := f) hx⟩)

end FourDNC
end
