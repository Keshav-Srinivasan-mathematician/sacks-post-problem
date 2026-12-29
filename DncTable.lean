import DncBounded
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

/-! A table predicts the odd bits using clopen tests of the input.
The even bits are available exactly. -/

abbrev Forecast := List Test
def predict (V : Forecast) (x : Tape) : Tape :=
  fun j => flag (yes (given x) (V.getD j []))

def checkTable (m : ℕ) (V : Forecast) : Test :=
  every ((List.range m).map fun j =>
    both (position j true) (evenPart (V.getD j [])) ++
    both (position j false) (negative (evenPart (V.getD j []))))

@[fun_prop] theorem checkTable_pr {A : Type} [Primcodable A] {m : A → ℕ}
    {V : A → Forecast} (hm : Primrec m) (hV : Primrec V) :
    Primrec fun a => checkTable (m a) (V a) := by unfold checkTable position; fun_prop

def askTable (V : Forecast) (a : Atom) := select (a.1 % 2 = 0) (lit (a.1 / 2,a.2))
  (cond a.2 (V.getD (a.1/2) []) (negative (V.getD (a.1/2) [])))

@[fun_prop] theorem askTable_pr {A : Type} [Primcodable A] {a : A → Atom}
    {V : A → Forecast} (hV : Primrec V) (ha : Primrec a) :
    Primrec fun i => askTable (V i) (a i) := by unfold askTable; fun_prop

theorem simulate_iff (x : Tape) (u : Test) (V : Forecast) :
    yes (given x) (substitute u (askTable V)) ↔
    yes (given (join x (predict V x))) u := by
  apply yes_rewrite
  intro a
  by_cases h : a.1 % 2 = 0
  · rw [askTable,select_pos h,yes_lit]; simp [given,join,h]
  · rw [askTable,select_neg h]
    cases hb : a.2 <;> simp [given,join,h,hb,predict]

variable {p : Cube} {f : Tape → Tape} {x : Tape} {m : ℕ} {V : Forecast}

theorem checks : x ∈ joint f (checkTable m V) ↔ SameBelow m (predict V x) (f x) := by
  change yes (given (join x (f x))) (checkTable m V) ↔ _
  simp only [checkTable,yes_every,List.forall_mem_map,List.mem_range,yes_append,yes_both,
    position,yes_lit,total_negative,even_yes,evens_join,SameBelow]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  cases he : f x j <;> simp [predict,given,join_odd,he]

theorem good_prediction (p : Cube) (hf : Measurable f) (m : ℕ) :
    ∃ V, (law p).real (joint f (checkTable m V))ᶜ ≤ 1/1000 := by
  let E := fun j : ℕ => {x | f x j = true}
  have he (j : ℕ) : MeasurableSet (E j) :=
    (measurableSet_singleton true).preimage ((measurable_pi_apply j).comp hf)
  choose C hc using fun j => clopen_error (μ := law p) (he j)
    (mul_pos (show (0:ℝ) < 1/2000 by norm_num) (rad_pos j))
  choose t ht using fun j => test_exists (hc j).1
  let V := (List.range m).map t
  have hv (j : ℕ) (hj : j < m) : V.getD j [] = t j := by
    simp [V,List.getD_eq_getElem?_getD,List.getElem?_range hj]
  have sub : (joint f (checkTable m V))ᶜ ⊆ ⋃ j, symmDiff (E j) (C j) := by
    intro x hx
    by_contra h
    apply hx
    refine checks.mpr fun j hj => ?_
    have hh : x ∉ symmDiff (E j) (C j) := fun h' => h (mem_iUnion.mpr ⟨j,h'⟩)
    have eq : x ∈ C j ↔ x ∈ E j :=
      ⟨fun a => Classical.byContradiction fun b => hh (Or.inr ⟨a,b⟩),
       fun b => Classical.byContradiction fun a => hh (Or.inl ⟨b,a⟩)⟩
    rw [← ht] at eq
    change (yes (given x) (t j) ↔ f x j = true) at eq
    simp only [predict,hv j hj,eq]
    cases f x j <;> simp
  exact ⟨V,(measureReal_mono sub).trans ((union_bound (fun j => (hc j).2)
    (rad_sum.mul_left _)).trans (by norm_num))⟩

end FourDNC
end
