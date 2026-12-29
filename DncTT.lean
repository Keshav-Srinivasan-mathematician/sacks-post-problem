import DncCompact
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

/-! Truth-table reductions here have primitive recursive codes for
their clopen tests. A finite sequence of queries chosen from earlier
answers can be expanded into a single such table. -/

def TruthTable (y x : Tape) :=
  ∃ t : ℕ → Test, Primrec t ∧ ∀ n, y n = true ↔ yes (given x) (t n)

theorem TruthTable.le {x y : Tape} (h : TruthTable y x) : degree y ≤ degree x := by
  obtain ⟨t,ht,he⟩ := h
  have eq : y = fun n => flag (yes (given x) (t n)) := by
    funext n
    rw [← he]
    cases y n <;> simp
  rw [eq]
  exact tab_below (Tab.flagTest ht) x

namespace Basis

variable {A : Type} [Primcodable A]

def iterate (init : A) (step : ℕ × A → Tape → A) : ℕ → Tape → A
  | 0, _ => init
  | n+1, x => step (n,iterate init step n x) x

theorem iterate_tab (init : A) {step : ℕ × A → Tape → A} (hs : Tab step) :
    Tab (iterate init step) := by
  obtain ⟨u,hu,he⟩ := hs
  let op := fun p : ℕ × Table A => connect p.2 (fun a => u (p.1,a))
  have hop : Primrec op := by unfold op; fun_prop
  have h := Primrec.nat_rec (Primrec.const (α := ℕ) (pureT init))
    (g := fun _ p => op p) (.mk (hop.comp Primrec.snd))
  have hp := h.comp (Primrec.const 0) Primrec.id
  refine ⟨_,hp,?_⟩
  intro n x b
  induction n generalizing b with
  | zero => exact realizes_pure x init b
  | succ n ih =>
    simp only [id] at ih ⊢
    simp only [Nat.rec,op,realizes_connect,he,iterate] at *
    simp only [ih,exists_eq_left']

def advance (q : ℕ → ℕ) (p : ℕ × Word) (x : Tape) :=
  cond (x (q (encode (p.1::p.2)))) p.2 (p.1::p.2)

def held (q : ℕ → ℕ) := iterate [] (advance q)

def answer (q : ℕ → ℕ) (n : ℕ) (x : Tape) :=
  x (q (encode (n :: held q n x)))

theorem advance_tab {q : ℕ → ℕ} (hq : Primrec q) : Tab (advance q) := by
  have h := Tab.read (i := fun p : ℕ × Word => q (encode (p.1::p.2))) (by fun_prop)
  exact h.map₂ (Tab.pure Primrec.id) (h := fun p => cond p.1 p.2.2 (p.2.1::p.2.2)) (by fun_prop)

theorem answer_tab {q : ℕ → ℕ} (hq : Primrec q) : Tab (answer q) :=
  (iterate_tab [] (advance_tab hq)).bind
    (Tab.read (i := fun p : ℕ × Word => q (encode (p.1::p.2))) (by fun_prop))

theorem held_step (q : ℕ → ℕ) (n : ℕ) (x : Tape) :
    held q (n+1) x = cond (answer q n x) (held q n x) (n :: held q n x) := rfl

theorem read_answers {q : ℕ → ℕ} {x y : Tape} (hq : Primrec q)
    (h : ∀ n, y n = answer q n x) : TruthTable y x := by
  obtain ⟨t,ht,he⟩ := (answer_tab hq).toTest
  exact ⟨t,ht,fun n => by rw [h,he]⟩

end Basis

end FourDNC
end
