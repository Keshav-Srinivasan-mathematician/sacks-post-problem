-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Markers

/-! # Encoding two tapes with adaptive delays

At stage n, the nth bits of both tapes are available before reading
any fresh bits. The residue of the marker records those two bits.
Only its delay depends on the fresh random bits.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Mixture.Rules
open Cyl
variable (R : Rules)


def child (a : Key) (r : Tape) : Site :=
  let t := (R.plan a).all.draw a.site.offset r
  ⟨a.add t.1,(R.plan a).len,t.2⟩

def stage (x r : Tape) : ℕ → Site
  | 0 => ⟨∅,0,1⟩
  | n+1 => R.child ⟨n,stage x r n,x n,r n⟩ r

def key (x r : Tape) (n : ℕ) : Key := ⟨n,R.stage x r n,x n,r n⟩

theorem stage_succ (x r n) : R.stage x r (n+1) = R.child (R.key x r n) r := rfl

theorem offset_step (x r n) : (R.stage x r n).offset < (R.stage x r (n+1)).offset := by
  rw [stage_succ]
  let a := R.key x r n
  change a.site.offset < ((R.plan a).L.fork (R.plan a).R |>.draw a.site.offset r).2
  rw [Lot.draw]
  split
  · exact (R.plan a).R.draw_le _ _
  · exact (R.plan a).L.draw_le _ _

theorem offset (x r n) : n < (R.stage x r n).offset := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact lt_of_le_of_lt ih (R.offset_step x r n)

theorem len (x r n) : n ≤ (R.stage x r n).len := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (R.grows (R.key x r n)).2.2

theorem stage_agree {x r y s n}
    (hx : y ∈ cell n x) (hr : s ∈ cell (R.stage x r n).offset r) :
    R.stage y s n = R.stage x r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl := R.offset_step x r n
    have h := ih (fun i hi => hx i (by omega)) (fun i hi => hr i (hi.trans hl))
    have he : R.key y s n = R.key x r n := by
      rw [key,key,h,hx n (by omega),hr n ((R.offset x r n).trans hl)]
    rw [stage_succ,stage_succ,he]
    unfold child
    rw [Lot.draw_agree (R.plan (R.key x r n)).all (k := (R.key x r n).site.offset) (r := r) (s := s) hr]

theorem key_agree {x r s n} (h : s ∈ cell (R.stage x r n).offset r) :
    R.key x s n = R.key x r n := by
  rw [key,key,R.stage_agree (mem n x) h,h n (R.offset _ _ _)]

theorem child_eq {x r s n} (h : s ∈ cell (R.stage x r n).offset r) :
    R.stage x s (n+1) = R.child (R.key x r n) s := by
  rw [stage_succ,R.key_agree h]

def delay (x r n) := ((R.plan (R.key x r n)).all.draw (R.stage x r n).offset r).1

def encode (x r : Tape) : Tape := fun i =>
  let n := i.unpair.1
  decide (Sparse.col (x n) (r n) (R.delay x r n) = i.unpair.2)

theorem recover (x r) : degree (weave x r) ≤ degree (R.encode x r) :=
  Sparse.decode (R.delay x r) (by simp [encode])

theorem stage_next (x r n) : endpoint (R.stage x r (n+1)).marks =
    Sparse.put n (endpoint (R.stage x r n).marks) (x n) (r n) (R.delay x r n) :=
  (R.key x r n).next_eq _

theorem stage_bit (x r m i j) :
    endpoint (R.stage x r m).marks (Nat.pair i j) =
    if i < m then R.encode x r (Nat.pair i j) else false := by
  induction m with
  | zero => simp [stage,endpoint,flag]
  | succ m ih =>
    rw [stage_next]
    by_cases h : i = m
    · subst i
      simp [Sparse.put,ih,encode,Nat.pair_eq_pair,eq_comm]
    · have he : Nat.pair i j ≠ Nat.pair m (Sparse.col (x m) (r m) (R.delay x r m)) := by
        intro e
        exact h (by simpa using congrArg (fun i : ℕ => i.unpair.1) e)
      rw [Sparse.put,if_neg he,ih]
      simp only [show i < m + 1 ↔ i < m by omega]

theorem bit_eq (x r n i) (h : i.unpair.1 < n) :
    endpoint (R.stage x r n).marks i = R.encode x r i := by
  simpa [h] using R.stage_bit x r n i.unpair.1 i.unpair.2

theorem encode_ct : Continuous (fun p : Tape × Tape => R.encode p.1 p.2) := by
  apply continuous_pi
  intro i
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x,r⟩
  let n := i.unpair.1 + 1
  have hi : i.unpair.1 < n := Nat.lt_succ_self _
  filter_upwards [((cell_open n x).prod (cell_open (R.stage x r n).offset r)).mem_nhds
    (show (x,r) ∈ cell n x ×ˢ cell (R.stage x r n).offset r from ⟨mem _ _,mem _ _⟩)] with p hp
  rw [← R.bit_eq _ _ _ _ hi,← R.bit_eq _ _ _ _ hi,R.stage_agree hp.1 hp.2]

theorem encode_degree : Cone fun x => ∀ r, degree (R.encode x r) = degree (weave x r) := by
  obtain ⟨a,ha⟩ := continuous_cone (R.encode_ct.comp (even_ct.prodMk odd_ct))
  refine ⟨a,fun x hx r => le_antisymm ?_ (R.recover x r)⟩
  simpa using ha _ (hx.trans (left x r))

#print axioms encode_degree
end Mixture.Rules

end Martin
end
