import DncCofinal
import Games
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

/-! Corollary 11.1. This optional file imports the cone theorem from
the supplied Martin-Borel project. Theorems A and B have no dependency
on that project. -/

variable {B : Tape} {f : Tape → Tape}

theorem decide_cone {P : Tape → Prop} (hp : MeasurableSet {x | P x})
    (hi : ∀ x y, degree B ≤ degree x → degree B ≤ degree y →
      degree x = degree y → (P x ↔ P y)) :
    OnCone P ∨ OnCone (fun x => ¬P x) := by
  let Q := fun x => degree B ≤ degree x ∧ P x
  have hm : MeasurableSet {x | Q x} := (meas_cone B).inter hp
  have hq : Martin.Invariant Q := by
    intro x y h
    change degree x = degree y at h
    apply propext
    exact ⟨fun ⟨hx,hp'⟩ => ⟨hx.trans h.le,(hi x y hx (hx.trans h.le) h).mp hp'⟩,
      fun ⟨hy,hp'⟩ => ⟨hy.trans h.ge,(hi x y (hy.trans h.ge) hy h).mpr hp'⟩⟩
  rcases Martin.borel_cone hq hm with ⟨C,hC⟩ | ⟨C,hC⟩
  · exact Or.inl ⟨C,fun x hx => (hC x hx).2⟩
  · exact Or.inr ⟨join B C,fun x hx h => hC x (join_le.mp hx).2 ⟨(join_le.mp hx).1,h⟩⟩

theorem cone_high (Φ : Numbering) (hf : Measurable f) (hi : InvariantOn B (augmented f))
    (hl : OnCone (fun x => ¬ degree (f x) ≤ degree x)) :
    OnCone (fun x => Avoid Φ x (join x (f x))) := by
  have hd : OnCone (fun x => Avoid Φ x (augmented f x)) ∨
      OnCone (fun x => ¬Avoid Φ x (augmented f x)) := by
    apply decide_cone (B := B) (measurable_avoid Φ measurable_id (measurable_aug hf))
    intro x y hx hy he
    have h := hi x y hx hy he
    exact ⟨fun a => (a.down he.ge).up h.le,fun a => (a.down he.le).up h.ge⟩
  rcases hd with h | ⟨C,hC⟩
  · exact h
  obtain ⟨x,hx,h⟩ := cofinal_four Φ hf hi.four hl C
  exact (hC x hx h).elim

theorem on_cone_alternatives (Φ : Numbering) (hf : Measurable f)
    (hi : InvariantOn B (augmented f)) :
    OnCone (fun x => degree (f x) ≤ degree x) ∨
    OnCone (fun x => Avoid Φ x (join x (f x))) := by
  have h : OnCone (fun x => degree (f x) ≤ degree x) ∨
      OnCone (fun x => ¬ degree (f x) ≤ degree x) := by
    apply decide_cone (B := B) (measurable_le hf measurable_id)
    intro x y hx hy he
    change degree (f x) ≤ degree x ↔ degree (f y) ≤ degree y
    rw [← joined_low f x,← joined_low f y,hi x y hx hy he,he]
  exact h.imp_right (cone_high Φ hf hi)

theorem corollary_11_1 (Φ : Numbering) (hf : Measurable f) (hi : InvariantOn B (augmented f)) :
    Xor' (OnCone (fun x => degree (f x) ≤ degree x))
         (OnCone (fun x => Avoid Φ x (join x (f x)))) := by
  apply exclusive (on_cone_alternatives Φ hf hi)
  intro hl hh
  obtain ⟨x,hx,hy⟩ := (hl.and hh).nonempty
  exact disjoint_events Φ f x hx hy

theorem cone_ce_upper (hf : Measurable f) (hi : InvariantOn B (augmented f))
    (hl : OnCone (fun x => ¬ degree (f x) ≤ degree x)) :
    OnCone (fun x => ∀ a, CEIn x a → degree (f x) ≤ degree (join x a) →
      degree (jump x) ≤ degree (join x a)) :=
  (cone_high standard hf hi hl).mono (fun _ h _ => pointwise (f := f) h)

end FourDNC
end
