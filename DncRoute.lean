import DncTower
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

/-! A chain of markers, one per level of the REA tower.

Successive finite checks are separated by an entry into a fixed
enumeration J. The entry times need not be the first such times. Two
chains for the same markers over the same base necessarily agree on
the smaller initial segment. The induction discards one level and
one marker at a time. -/

namespace Tower

def skip : ℕ → Word → Word
  | 0, w => w
  | n+1, w => skip n w.tail

theorem skip_succ (n : ℕ) (w : Word) : skip (n+1) w = (skip n w).tail := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih w.tail

def Route (us : Stack) (J : Listing) : ℕ → Word → ℕ → ℕ → Tape → Prop
  | 0, _, b, t, z => b ≤ t ∧ Valid us b t z
  | k+1, w, b, t, z => ∃ s r, b ≤ s ∧ Valid us b s z ∧
      snapshot J (base us z) s (atD w 0) = false ∧
      snapshot J (base us z) r (atD w 0) = true ∧
      Route us J k w.tail r t z

variable {us : Stack} {u J : Listing} {k s t b r : ℕ} {w : Word} {z : Tape}

theorem Route.starts (h : Route us J k w b t z) :
    ∃ s, b ≤ s ∧ Valid us b s z := by
  cases k with
  | zero => exact ⟨t,h⟩
  | succ k =>
    rw [Route] at h
    obtain ⟨s,_,hs,hv,_⟩ := h
    exact ⟨s,hs,hv⟩

theorem Route.lower (h : Route (u::us) J k w b t z) :
    Route us J k w b t (evens z) := by
  induction k generalizing w b with
  | zero =>
    rw [Route] at h ⊢
    exact ⟨h.1,h.2.1⟩
  | succ k ih =>
    rw [Route] at h ⊢
    obtain ⟨s,r,h₁,h₂,h₃,h₄,hh⟩ := h
    exact ⟨s,r,h₁,h₂.1,h₃,h₄,ih hh⟩

theorem Route.extend (h : Route us J k w b t z)
    (hn : snapshot J (base us z) t (atD (skip k w) 0) = false)
    (hy : snapshot J (base us z) r (atD (skip k w) 0) = true)
    (hs : r ≤ s) (hv : Valid us r s z) :
    Route us J (k+1) w b s z := by
  induction k generalizing w b with
  | zero =>
    rw [Route] at h
    rw [Route.eq_def]
    exact ⟨t,r,h.1,h.2,hn,hy,hs,hv⟩
  | succ k ih =>
    rw [Route] at h ⊢
    obtain ⟨t₀,r₀,h₁,h₂,h₃,h₄,hh⟩ := h
    exact ⟨t₀,r₀,h₁,h₂,h₃,h₄,ih hh hn hy⟩

theorem before {x : Tape} {i : ℕ} (hs : snapshot J x s i = false)
    (hr : snapshot J x r i = true) : s < r := by
  by_contra! h
  exact Bool.false_ne_true (hs.symm.trans
    ((flag_true _).mpr (J.rises _ _ h ((flag_true _).mp hr))))

theorem same_both {x y : Tape} {m : ℕ} (he : SameBelow m (evens x) (evens y))
    (ho : SameBelow m (odds x) (odds y)) : SameBelow m x y := by
  intro i hi
  have h : join (evens x) (odds x) i = join (evens y) (odds y) i := by
    unfold join
    split
    · exact he _ (by omega)
    · exact ho _ (by omega)
  exact (congrFun (join_split x) i).symm.trans (h.trans (congrFun (join_split y) i))

theorem shift_one {x y : Tape} {m q l : ℕ}
    (h : Valid (u::us) b s x) (h' : Valid (u::us) r t y)
    (hb : m ≤ b) (hr : m ≤ r) (hs : s ≤ q) (hqt : q ≤ t)
    (he : SameBelow q (evens x) (evens y))
    (hl : l < m) (hy : odds x l = true) : odds y l = true := by
  have hc := (h.2 l (hl.trans_le hb)).mp hy
  exact (h'.2 l (hl.trans_le hr)).mpr
    (hc.transfer (hs.trans hqt) (fun j hj => he j (hj.trans_le hs)))

/-- A comparison of two possible computations at the same markers.
No decision as to which of the two oracles is genuine is required. -/
theorem agreement (us : Stack) {w : Word} {b b' t t' : ℕ} {z z' : Tape}
    (he : base us z = base us z')
    (h : Route us J us.length w b t z) (h' : Route us J us.length w b' t' z') :
    SameBelow (min b b') z z' := by
  induction us generalizing w b b' t t' z z' with
  | nil => exact fun i _ => congrFun he i
  | cons u us ih =>
    rw [List.length_cons,Route] at h h'
    obtain ⟨s,r,hb,hv,hn,hy,ht⟩ := h
    obtain ⟨s',r',hb',hv',hn',hy',ht'⟩ := h'
    have h₁ : s ≤ min r r' :=
      le_min (before hn hy).le (before hn (he.symm ▸ hy')).le
    have h₂ : s' ≤ min r r' :=
      le_min (before hn' (he ▸ hy)).le (before hn' hy').le
    have same : SameBelow (min r r') (evens z) (evens z') := ih he ht.lower ht'.lower
    obtain ⟨a,ha,hva⟩ := ht.starts
    obtain ⟨a',ha',hva'⟩ := ht'.starts
    apply same_both
    · exact fun i hi => same i (by omega)
    intro i hi
    have fwd : odds z i = true → odds z' i = true :=
      shift_one hv hva' (min_le_left _ _) (by omega) h₁ (by omega) same hi
    have rev : odds z' i = true → odds z i = true :=
      shift_one hv' hva (min_le_right _ _) (by omega) h₂ (by omega)
        (fun j hj => (same j hj).symm) hi
    cases a₁ : odds z i <;> cases a₂ : odds z' i <;> simp_all only [Bool.false_eq_true,
      false_implies,implies_true,not_true_eq_false,imp_false]

end Tower

end FourDNC
end
