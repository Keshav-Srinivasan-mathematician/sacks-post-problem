import DncBasis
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

/-! A pointwise example, without any degree-invariant choice. -/

def violation (Φ : Numbering) (z : Tape) :=
  ∃ e, (odds z e).toNat ∈ Φ.eval e (evens z) e

theorem violation_search (Φ : Numbering) : Search (fun _ : ℕ => violation Φ) := by
  have h : Primrec Bool.toNat := Primrec.dom_bool _
  have he := search_evens (Φ.search (e := fun d : ℕ × Atom => d.2.1)
    (n := fun d => d.2.1) (m := fun d => d.2.2.toNat)
    (by fun_prop) (by fun_prop) (h.comp (by fun_prop)))
  have ht := Tab.read (i := fun d : ℕ × Atom => 2*d.2.1+1) (by fun_prop)
  have hb := (ht.pair (Tab.pure (f := fun d => d.2.2) (by fun_prop))).query
    (r := fun a => a.1 = a.2) (by fun_prop)
  apply (hb.search.and he).ex.iff
  intro n z
  constructor
  · rintro ⟨⟨e,b⟩,heq,hm⟩
    change odds z e = b at heq
    exact ⟨e,by rw [heq]; exact hm⟩
  · rintro ⟨e,he'⟩
    exact ⟨(e,odds z e),rfl,he'⟩

theorem has_binary (Φ : Numbering) (x : Tape) : ∃ z, ¬violation Φ (join x z) := by
  let z := fun e => flag (0 ∈ Φ.eval e x e)
  refine ⟨z,?_⟩
  simp only [violation,odds_join,evens_join]
  rintro ⟨e,he⟩
  by_cases h : 0 ∈ Φ.eval e x e
  · have hz : z e = true := (flag_true _).mpr h
    rw [hz] at he
    exact Nat.zero_ne_one (Part.mem_unique h he)
  · have hz : z e = false := (flag_false _).mpr h
    rw [hz] at he
    exact h he

theorem jump_monotone {x y : Tape} (h : degree x ≤ degree y) :
    degree (jump x) ≤ degree (jump y) :=
  ((ce_in jump_ce x).up h).le_jump

/-- The example on the last page. In fact the witness cannot have
finite REA degree over the base. -/
theorem superlow_example (Φ : Numbering) (x : Tape) :
    ∃ z : Tape, DNC Φ x (fun e => (z e).toNat) ∧
      TruthTable (jump (join x z)) (jump x) ∧
      degree x < degree (join x z) ∧ degree (join x z) < degree (jump x) ∧
      Avoid Φ x (join x z) ∧ ¬ FiniteREA x (join x z) := by
  obtain ⟨z,hz,ht⟩ := Basis.choose_low (violation_search Φ) (has_binary Φ x)
  simp only [violation,odds_join,evens_join] at hz
  have hd : DNC Φ x (fun e => (z e).toNat) :=
    fun e m hm he => hz ⟨e,by rw [show (z e).toNat = m from he]; exact hm⟩
  have ha : Avoid Φ x (join x z) :=
    ⟨_,show oracle z ≤ᵀ oracle (join x z) from second_le _ _,hd⟩
  have hl : degree x < degree (join x z) := lt_of_le_not_ge (below_join _ _)
    (fun h => no_self Φ x (ha.up h))
  have hu : degree (join x z) < degree (jump x) :=
    lt_of_lt_of_le (Oracle.strict _) ht.le
  exact ⟨z,hd,ht,hl,hu,ha,fun h => hu.not_ge (finite_rea_complete h ha)⟩

end FourDNC
end
