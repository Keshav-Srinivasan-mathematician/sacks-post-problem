import DncTT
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

/-! A relative truth-table low basis argument. For each successive
jump question we impose divergence if the resulting closed class
is still nonempty. Previously imposed divergence is retained. -/

namespace Basis
variable {B : Tape → Prop} {x : Tape} {q : ℕ → ℕ}

def Excluded (B : Tape → Prop) (w : Word) (y : Tape) :=
  B y ∨ ∃ j ∈ w, jump y j = true

theorem excluded_search (hb : Search (fun _ : ℕ => B)) : Search (Excluded B) := by
  have h := (show Search (fun i y => jump y i = true) from jump_ce).pre
    (f := @Prod.snd Word ℕ) Primrec.snd
  have hw := Query.pure (check_member (@Primrec.snd Word ℕ _ _) Primrec.fst)
  exact search_or (hb.pre (Primrec.const 0)) (hw.search.and h).ex

def Blocked (B : Tape → Prop) (w : Word) (x : Tape) :=
  ∀ z, Excluded B w (join x z)

theorem decisions (hb : Search (fun _ : ℕ => B)) :
    ∃ q : ℕ → ℕ, Primrec q ∧
      ∀ x w, jump x (q (encode w)) = true ↔ Blocked B w x := by
  have h := search_forall (excluded_search hb)
  let f := fun x n => flag (Blocked B (parse Word n) x)
  have hf : CE f := (h.pre (parse_pr Word)).iff (fun _ _ => (flag_true _).symm)
  obtain ⟨q,hq,he⟩ := hf.complete
  exact ⟨q,hq,fun x w => by rw [← he]; simp [f]⟩

theorem excluded_cons (B : Tape → Prop) (j : ℕ) (w : Word) (y : Tape) :
    Excluded B (j::w) y ↔ Excluded B w y ∨ jump y j = true := by
  simp only [Excluded,List.mem_cons,or_and_right,exists_or,exists_eq_left]
  simp only [or_comm,or_assoc,or_left_comm]

def remainder (B : Tape → Prop) (x : Tape) (w : Word) :=
  {z | ¬Excluded B w (join x z)}

theorem closed_remainder (hb : Search (fun _ : ℕ => B)) (x : Tape) (w : Word) :
    IsClosed (remainder B x w) :=
  ((search_open (excluded_search hb) w).preimage (continuous_right x)).isClosed_compl

theorem shrink (B : Tape → Prop) (x : Tape) (q : ℕ → ℕ) (n : ℕ) :
    remainder B x (held q (n+1) (jump x)) ⊆ remainder B x (held q n (jump x)) := by
  rw [held_step]
  cases h : answer q n (jump x) with
  | true => exact subset_refl _
  | false =>
    intro z hz e
    exact hz ((excluded_cons _ _ _ _).mpr (Or.inl e))

theorem choose_low (hb : Search (fun _ : ℕ => B))
    (hne : ∃ z, ¬B (join x z)) :
    ∃ z, ¬B (join x z) ∧ TruthTable (jump (join x z)) (jump x) := by
  obtain ⟨q,hq,hq'⟩ := decisions hb
  have ha (n) : answer q n (jump x) = true ↔ Blocked B (n::held q n (jump x)) x :=
    hq' _ _
  let E := fun n => remainder B x (held q n (jump x))
  have nonempty (n : ℕ) : (E n).Nonempty := by
    induction n with
    | zero =>
      obtain ⟨z,hz⟩ := hne
      exact ⟨z,show ¬Excluded B [] (join x z) by simp [Excluded,hz]⟩
    | succ n ih =>
      unfold E
      rw [held_step]
      cases h : answer q n (jump x) with
      | true => exact ih
      | false =>
        have h' : ¬Blocked B (n::held q n (jump x)) x :=
          fun e => Bool.false_ne_true (h.symm.trans ((ha n).mpr e))
        unfold Blocked at h'
        push_neg at h'
        exact h'
  have closed (n : ℕ) : IsClosed (E n) := closed_remainder hb _ _
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    E (shrink B x q) nonempty (closed 0).isCompact closed
  have h (n : ℕ) : ¬ Excluded B (held q n (jump x)) (join x z) := mem_iInter.mp hz n
  refine ⟨z,fun e => h 0 (Or.inl e),read_answers hq (fun n => ?_)⟩
  cases e : answer q n (jump x) with
  | true => exact ((excluded_cons _ _ _ _).mp ((ha n).mp e z)).resolve_left (h n)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro he
    have hn := h (n+1)
    rw [held_step,e,cond_false] at hn
    exact hn ((excluded_cons _ _ _ _).mpr (Or.inr he))

end Basis

end FourDNC
end
