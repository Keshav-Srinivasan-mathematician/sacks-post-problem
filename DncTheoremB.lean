import DncArslanov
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

/-! Theorem B and the Sacks conclusion, deduced from the same
parameter as Theorem A via relative Arslanov completeness. -/

open scoped Classical
variable {Φ : Numbering} {B : Tape} {f : Tape → Tape} {p : Cube}

theorem measurable_ce (h : CE f) : Measurable f := by
  apply measurable_pi_iff.mpr
  intro j
  let E := {x | f x j = true}
  have he : MeasurableSet E := search_meas h j
  have e : (fun x => f x j) = E.piecewise (fun _ => true) (fun _ => false) := by
    funext x
    cases hx : f x j <;> simp [E,Set.piecewise,hx]
  rw [e]
  exact measurable_const.piecewise he measurable_const

theorem Majorant.ce_alternatives (hp : Majorant Φ B p) (he : CE f) (hi : Symmetry B f) :
    (∀ᵐ x ∂law p, degree (f x) ≤ degree x) ∨
    (∀ᵐ x ∂law p, degree (jump x) ≤ degree (join x (f x))) := by
  rcases alternatives hp (measurable_ce he) hi with h | h
  · exact .inl h
  · exact .inr (h.mono fun x hx => arslanov (ce_in he x) hx)

theorem Majorant.ce_dichotomy (hp : Majorant Φ B p) (he : CE f) (hi : Symmetry B f) :
    Xor' (∀ᵐ x ∂law p, degree (f x) ≤ degree x)
         (∀ᵐ x ∂law p, degree (jump x) ≤ degree (join x (f x))) := by
  apply exclusive (hp.ce_alternatives he hi)
  intro h₀ h₁
  obtain ⟨x,hx,hy⟩ := (h₀.and h₁).exists
  exact (Oracle.strict x).not_ge (hy.trans (join_le.mpr ⟨le_rfl,hx⟩))

/-- Both dichotomies for a single product probability. -/
theorem theoremAB (Φ : Numbering) (B : Tape) :
    ∃ p : Cube, (∀ᵐ x ∂law p, degree B ≤ degree x) ∧
      (∀ f : Tape → Tape, Measurable f → Symmetry B f →
        Xor' (∀ᵐ x ∂law p, degree (f x) ≤ degree x)
             (∀ᵐ x ∂law p, Avoid Φ x (join x (f x)))) ∧
      (∀ f : Tape → Tape, Enumerates f → Symmetry B f →
        Xor' (∀ᵐ x ∂law p, degree (f x) ≤ degree x)
             (∀ᵐ x ∂law p, degree (jump x) ≤ degree (join x (f x)))) := by
  obtain ⟨p,hp⟩ := fixed_parameter Φ B
  exact ⟨p,hp.on_cone,fun _ hf hi => hp.dichotomy hf hi,
    fun _ hf hi => hp.ce_dichotomy hf.ce hi⟩

theorem theoremB (B : Tape) :
    ∃ p : Cube, (∀ᵐ x ∂law p, degree B ≤ degree x) ∧
      ∀ i, Symmetry B (Oracle.W i) →
        Xor' (∀ᵐ x ∂law p, degree (Oracle.W i x) ≤ degree x)
             (∀ᵐ x ∂law p, degree (jump x) ≤ degree (join x (Oracle.W i x))) := by
  obtain ⟨p,hp⟩ := fixed_parameter standard B
  exact ⟨p,hp.on_cone,fun i => hp.ce_dichotomy (ce_index i)⟩

def InvariantOn (B : Tape) (f : Tape → Tape) :=
  ∀ x y, degree B ≤ degree x → degree B ≤ degree y →
    degree x = degree y → degree (f x) = degree (f y)

theorem join_eq {x x' y y' : Tape} (hx : degree x = degree x')
    (hy : degree y = degree y') : degree (join x y) = degree (join x' y') := by
  have h (z : Tape) : degree (join x y) ≤ degree z ↔ degree (join x' y') ≤ degree z := by
    rw [join_le,join_le,hx,hy]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem InvariantOn.aug (h : InvariantOn B f) : InvariantOn B (augmented f) :=
  fun x y hx hy he => join_eq he (h x y hx hy he)

theorem InvariantOn.four (h : InvariantOn B (augmented f)) : Symmetry B f := by
  intro x hx b z
  exact h _ _ hx (by rwa [gen_degree]) (gen_degree b z x).symm

theorem no_middle_four (B : Tape) (hf : CE f) (hi : Symmetry B f) :
    ¬ ∀ x, degree B ≤ degree x →
        degree x < degree (f x) ∧ degree (f x) < degree (jump x) := by
  intro hm
  obtain ⟨p,hp⟩ := fixed_parameter standard B
  rcases hp.ce_alternatives hf hi with h | h
  · obtain ⟨x,hx,hy⟩ := (hp.on_cone.and h).exists
    exact (hm x hx).1.not_ge hy
  · obtain ⟨x,hx,hy⟩ := (hp.on_cone.and h).exists
    exact (hm x hx).2.not_ge (hy.trans (join_le.mpr ⟨(hm x hx).1.le,le_rfl⟩))

theorem sacks_on_cone (B : Tape) :
    ¬ ∃ f : Tape → Tape, Enumerates f ∧ InvariantOn B f ∧
      ∀ x, degree B ≤ degree x → degree x < degree (f x) ∧ degree (f x) < degree (jump x) := by
  rintro ⟨f,hf,hi,hm⟩
  exact no_middle_four B hf.ce hi.aug.four hm

/-- Sacks's original problem, via Theorems A and B. -/
theorem sacks_post :
    ¬ ∃ i : ℕ, (∀ x y, degree x = degree y → degree (Oracle.W i x) = degree (Oracle.W i y)) ∧
      ∀ x, degree x < degree (Oracle.W i x) ∧ degree (Oracle.W i x) < degree (jump x) := by
  rintro ⟨i,hi,hm⟩
  exact sacks_on_cone (fun _ => false) ⟨Oracle.W i,(in_list _).mpr ⟨i,rfl⟩,
    fun x y _ _ => hi x y,fun x _ => hm x⟩

end FourDNC
end
