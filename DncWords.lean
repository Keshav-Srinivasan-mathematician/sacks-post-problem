import DncName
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

/-! Finite words over the alphabet 0,...,1000, with unbounded output
codes. Lists have an injective encoding which includes the length. -/

abbrev Word := List ℕ
def prefixOf (a : ℕ → ℕ) (n : ℕ) : Word := (List.range n).map a
def atD (w : Word) (j : ℕ) := w.getD j 0

theorem at_prefix {j n : ℕ} (a : ℕ → ℕ) (h : j < n) :
    atD (prefixOf a n) j = a j := by
  simp [atD,prefixOf,List.getD_eq_getElem?_getD,List.getElem?_range h]

def Near (r a b : ℕ) := a ≤ b + r ∧ b ≤ a + r
def Close (n r : ℕ) (v w : Word) := ∀ j < n, Near r (atD v j) (atD w j)

theorem Near.symm {r a b : ℕ} (h : Near r a b) : Near r b a := ⟨h.2,h.1⟩
theorem Near.plus {r s a b c : ℕ} (h : Near r a b) (k : Near s b c) :
    Near (r+s) a c := by unfold Near at *; omega

theorem Close.symm {n r : ℕ} {a b : Word} (h : Close n r a b) :
    Close n r b a := fun j hj => (h j hj).symm

theorem Close.plus {n r s : ℕ} {a b c : Word} (h : Close n r a b) (k : Close n s b c) :
    Close n (r+s) a c := fun j hj => (h j hj).plus (k j hj)

def grow (l : List Word) :=
  (List.range 1001).flatMap fun b => l.map (fun w => b :: w)

def vocab : ℕ → List Word
  | 0 => [[]]
  | n+1 => grow (vocab n)

theorem mem_vocab {n : ℕ} {w : Word} :
    w ∈ vocab n ↔ w.length = n ∧ ∀ b ∈ w, b ≤ 1000 := by
  induction n generalizing w with
  | zero => cases w <;> simp [vocab]
  | succ n ih =>
    cases w with
    | nil => simp [vocab,grow]
    | cons b w =>
      simp only [vocab,grow,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        exists_eq_right_right,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      simp [ih,and_assoc,and_comm,and_left_comm,Nat.lt_succ_iff]

theorem vocab_nodup (n : ℕ) : (vocab n).Nodup := by
  induction n with
  | zero => simp [vocab]
  | succ n ih =>
    rw [vocab,grow,List.nodup_flatMap]
    constructor
    · exact fun b _ => ih.map (fun u v h => (List.cons.inj h).2)
    · apply List.nodup_range.imp
      intro a b hab
      apply List.disjoint_iff_ne.mpr
      intro v hv w hw h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hw
      exact hab (List.cons.inj h).1

theorem prefix_mem {a : ℕ → ℕ} (ha : ∀ j, a j ≤ 1000) (n : ℕ) :
    prefixOf a n ∈ vocab n := by
  rw [mem_vocab]
  refine ⟨by simp [prefixOf],?_⟩
  intro b hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact ha j

def balls (n r : ℕ) (w : Word) : List Word :=
  (vocab n).filter fun v => flag (Close n r v w)

theorem mem_balls {v w : Word} {n r : ℕ} :
    v ∈ balls n r w ↔ v ∈ vocab n ∧ Close n r v w := by simp [balls]

theorem balls_nodup (n r : ℕ) (w : Word) : (balls n r w).Nodup :=
  (vocab_nodup n).filter _

theorem balls_sub {n r s : ℕ} {v w : Word} (h : Close n s v w) :
    (balls n r v).toFinset ⊆ (balls n (r+s) w).toFinset := by
  intro u hu
  obtain ⟨ha,hb⟩ := mem_balls.mp (List.mem_toFinset.mp hu)
  exact List.mem_toFinset.mpr (mem_balls.mpr ⟨ha,hb.plus h⟩)

theorem balls_voc (n r : ℕ) (w : Word) :
    (balls n r w).toFinset ⊆ (vocab n).toFinset := fun _ hu =>
  List.mem_toFinset.mpr (mem_balls.mp (List.mem_toFinset.mp hu)).1

section EffectiveData
variable {A B : Type} [Primcodable A] [Primcodable B]

@[fun_prop] theorem atD_pr {w : A → Word} {j : A → ℕ} (hw : Primrec w) (hj : Primrec j) :
    Primrec fun a => atD (w a) (j a) := by unfold atD; fun_prop

@[fun_prop] theorem near_pr {r x y : A → ℕ} (hr : Primrec r) (hx : Primrec x) (hy : Primrec y) :
    Check fun a => Near (r a) (x a) (y a) := by unfold Near; fun_prop

theorem check_all_lt {n : A → ℕ} {p : A → ℕ → Prop} (hn : Primrec n)
    (hp : Check fun b : A × ℕ => p b.1 b.2) :
    Check fun a => ∀ j < n a, p a j :=
  (Check.allList (Primrec.list_range.comp hn) hp).iff fun _ => by simp

@[fun_prop] theorem close_pr {n r : A → ℕ} {x y : A → Word} (hn : Primrec n)
    (hr : Primrec r) (hx : Primrec x) (hy : Primrec y) :
    Check fun a => Close (n a) (r a) (x a) (y a) := by
  exact check_all_lt (p := fun a j => Near (r a) (atD (x a) j) (atD (y a) j)) hn (by fun_prop)

@[fun_prop] theorem grow_pr : Primrec grow := by unfold grow; fun_prop
@[fun_prop] theorem vocab_pr : Primrec vocab := by
  have h := Primrec.nat_rec (Primrec.const (α := ℕ) ([[]] : List Word))
    (g := fun _ p => grow p.2) (.mk (by fun_prop))
  have h' := h.comp (Primrec.const 0) Primrec.id
  convert h' using 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [vocab,ih]; rfl

theorem pfilter {l : A → List B} {p : A → B → Prop} (hl : Primrec l)
    (hp : Check fun b : A × B => p b.1 b.2) :
    Primrec fun a => (l a).filter (fun b => flag (p a b)) := by
  have h : Primrec fun a => (l a).flatMap fun b => select (p a b) [b] [] :=
    pflat hl (pselect hp (by fun_prop) (by fun_prop))
  convert h using 1
  funext a
  induction l a with
  | nil => rfl
  | cons b l ih => by_cases e : p a b <;> simp [e,ih]

@[fun_prop] theorem balls_pr {n r : A → ℕ} {w : A → Word}
    (hn : Primrec n) (hr : Primrec r) (hw : Primrec w) :
    Primrec fun a => balls (n a) (r a) (w a) :=
  pfilter (p := fun a v => Close (n a) (r a) v (w a)) (vocab_pr.comp hn) (by fun_prop)

end EffectiveData

end FourDNC
end
