-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Tails

/-! # Reading one open gate at a random minimum

At a fixed finite word length the lower bound on a minimum eventually
reaches its exact word. Compare this enumeration with an open event.
If the true event first appears too late, the actual word must be the
greatest lower bound already announced at that stage. For fixed earlier
information at most one word is lost.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200


theorem Cyl.cell_mass (d : ℕ) (x : Tape) : coin (cell d x) = ML.cost d := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ML.cost_ne_top _)).mp
  change coin.real (cell d x) = _
  induction d with
  | zero =>
    rw [show cell 0 x = univ by ext; simp [cell],ML.cost_zero]
    simp
  | succ d ih =>
    have h := split_total d x
    rw [equal_mass d x] at h
    rw [ML.cost_add,ENNReal.toReal_mul,show (ML.cost 1).toReal = 1/2 by norm_num [ML.cost]]
    rw [equal_mass d x]
    linarith

namespace Gates
open Least ML
variable {X : Type} [TopologicalSpace X]

def key (d : ℕ) (w : Tape) : Cube (Fin d) := fun k => w k

theorem key_ct (d) : Continuous (key d) := continuous_pi fun _ => continuous_apply _

theorem key_before {d w z} (h : Before (key d w) (key d z)) : Before w z := by
  obtain ⟨j,hj,hw,hz⟩ := h
  exact ⟨j,fun k hk => hj ⟨k,hk.trans j.isLt⟩ hk,hw,hz⟩

def lower (d : ℕ) (R : Set (X × Tape)) :=
  {p : X × Cube (Fin d) | ¬∃ y, (p.1,y) ∈ R ∧ Before (key d y) p.2}

theorem lower_open (d : ℕ) {R : Set (X × Tape)} (hr : IsClosed R) : IsOpen (lower d R) := by
  have hc : IsClosed {q : (X × Cube (Fin d)) × Tape |
      (q.1.1,q.2) ∈ R ∧ Before (key d q.2) q.1.2} := by
    rw [setOf_and]
    have h : IsClosed {p : Cube (Fin d) × Cube (Fin d) | Before p.1 p.2} := isClosed_discrete _
    exact (hr.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (h.preimage (((key_ct _).comp continuous_snd).prodMk continuous_fst.snd))
  exact (closed_exists hc).isOpen_compl

variable {d : ℕ}

def largest (V : Set (X × Cube (Fin d))) :=
  {p | p ∈ V ∧ ∀ w, Before p.2 w → (p.1,w) ∉ V}

theorem largest_open {V : Set (X × Cube (Fin d))} (hv : IsClopen V) :
    IsOpen (largest V) := by
  rw [largest,setOf_and,setOf_forall]
  apply hv.isOpen.inter
  apply isOpen_iInter_of_finite
  intro w
  simp only [imp_iff_not_or,setOf_or]
  have h : IsOpen {v : Cube (Fin d) | ¬Before v w} := isOpen_discrete _
  exact (h.preimage continuous_snd).union
    (hv.isClosed.isOpen_compl.preimage (continuous_fst.prodMk continuous_const))

omit [TopologicalSpace X] in
theorem largest_unique {V : Set (X × Cube (Fin d))} {x u v}
    (hu : (x,u) ∈ largest V) (hv : (x,v) ∈ largest V) : u = v := by
  by_contra hn
  rcases before_or hn with h|h
  · exact hu.2 v h hv.1
  · exact hv.2 u h hu.1

def first (U : ℕ → Set X) (n : ℕ) := {x | x ∈ U n ∧ ∀ j < n, x ∉ U j}

theorem first_open {U : ℕ → Set X} (h : ∀ n, IsClopen (U n)) (n) : IsOpen (first U n) := by
  rw [show first U n = U n \ ⋃ j ∈ Iio n, U j by ext; simp [first]]
  exact (h n).isOpen.sdiff ((finite_Iio n).isClosed_biUnion fun j _ => (h j).isClosed)

omit [TopologicalSpace X] in
theorem first_unique {U : ℕ → Set X} {x n k}
    (h : x ∈ first U n) (h' : x ∈ first U k) : n = k :=
  le_antisymm (not_lt.mp fun ht => h.2 k ht h'.1) (not_lt.mp fun ht => h'.2 n ht h.1)

def loss (U : ℕ → Set X) (V : ℕ → Set (X × Cube (Fin d))) :=
  {p : X × Tape | ∃ n, p.1 ∈ first U n ∧ (p.1,key d p.2) ∈ largest (V n)}

def denial (U : ℕ → Set X) (V : ℕ → Set (X × Cube (Fin d))) :=
  {p : X × Tape | ∃ n, p.1 ∉ U n ∧ (p.1,key d p.2) ∈ V n}

omit [TopologicalSpace X] in
theorem loss_size (U : ℕ → Set X) (V : ℕ → Set (X × Cube (Fin d))) (x) :
    coin {w | (x,w) ∈ loss U V} ≤ cost d := by
  by_cases h : ∃ w, (x,w) ∈ loss U V
  · obtain ⟨w,n,hn,hv⟩ := h
    rw [← Cyl.cell_mass d w]
    apply measure_mono
    rintro y ⟨j,hj,hw⟩ k hk
    obtain rfl := first_unique hn hj
    exact congrFun (largest_unique hw hv) ⟨k,hk⟩
  · rw [show {w | (x,w) ∈ loss U V} = ∅ from eq_empty_of_forall_notMem (not_exists.mp h),
      measure_empty]
    exact bot_le

structure Signals (X : Type) [TopologicalSpace X] where
  say : Bool → Set X
  err : Set X
  open_say : ∀ b, IsOpen (say b)
  open_err : IsOpen err

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]

theorem open_gate (d : ℕ) {R : Set (X × Tape)} (hr : IsClosed R) {E : Set X} (he : IsOpen E) :
    ∃ S : Signals (X × Tape), (∀ x, coin {w | (x,w) ∈ S.err} ≤ cost d) ∧
      ∀ x w, Minimum {y | (x,y) ∈ R} w → (x,w) ∉ S.err →
      ∀ b, (x,w) ∈ S.say b ↔ flag (x ∈ E) = b := by
  obtain ⟨U,hu,hu',heq⟩ := clopen_approx he
  obtain ⟨V,hv,hv',hrq⟩ := clopen_approx (lower_open d hr)
  have hc : Continuous (fun p : X × Tape => (p.1,key d p.2)) :=
    continuous_fst.prodMk ((key_ct d).comp continuous_snd)
  have hbad : IsOpen (loss U V) := by
    rw [loss,setOf_exists]
    apply isOpen_iUnion
    intro n
    rw [setOf_and]
    exact ((first_open hu _).preimage continuous_fst).inter ((largest_open (hv _)).preimage hc)
  have hno : IsOpen (denial U V) := by
    rw [denial,setOf_exists]
    apply isOpen_iUnion
    intro n
    rw [setOf_and]
    exact ((hu n).isClosed.isOpen_compl.preimage continuous_fst).inter
      ((hv n).isOpen.preimage hc)
  let S : Signals (X × Tape) := {
    say := fun b => if b then Prod.fst ⁻¹' E else denial U V
    err := loss U V
    open_say := fun b => by cases b; exact hno; exact he.preimage continuous_fst
    open_err := hbad }
  refine ⟨S,loss_size _ _,fun x w hm hs b => ?_⟩
  cases b
  case true => simp [S,flag]
  change (x,w) ∈ denial U V ↔ flag (x ∈ E) = false
  simp only [flag,decide_eq_false_iff_not]
  constructor
  · rintro ⟨k,hk,hkw⟩ hE
    have hx : ∃ n, x ∈ U n := mem_iUnion.mp (heq.symm ▸ hE)
    let n := Nat.find hx
    have hn : x ∈ first U n := ⟨Nat.find_spec hx,fun _ h => Nat.find_min hx h⟩
    have hkn : k ≤ n := le_of_not_gt fun h => hk (hu' h.le hn.1)
    apply hs
    refine ⟨n,hn,hv' hkn hkw,?_⟩
    intro v h hvn
    have hlow := mem_iUnion.mpr ⟨n,hvn⟩
    rw [hrq] at hlow
    exact hlow ⟨w,hm.1,h⟩
  · intro hn
    have hl : (x,key d w) ∈ lower d R :=
      fun ⟨y,hy,h⟩ => hm.2 y hy (key_before h)
    rw [← hrq] at hl
    obtain ⟨n,hv⟩ := mem_iUnion.mp hl
    exact ⟨n,fun hx => hn (heq ▸ mem_iUnion.mpr ⟨n,hx⟩),hv⟩

#print axioms open_gate
end Gates

end Martin
end
