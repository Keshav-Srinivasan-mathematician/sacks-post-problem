-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Mass
import Scores
import Decode

/-! # A countable family of probability estimates

Each question specifies a decoder, a clopen restriction on the
random tape, and a bit number. Its coordinates store unnormalized
predicted integrals over clopen sets of marks.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

set_option linter.unusedSectionVars false
namespace Estimates
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

local instance ctClopen {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y] [SecondCountableTopology Y] : Countable (Clopens Y) :=
  Clopens.countable_iff_secondCountable.mpr inferInstance

abbrev Advice := ℕ × Clopens Tape
abbrev Question := Advice × ℕ
abbrev Index (X : Type) [TopologicalSpace X] := Question × Clopens X
abbrev Param (X : Type) [TopologicalSpace X] := Box (Index X)
abbrev State (X : Type) [TopologicalSpace X] := Tape × Param X

structure Survey (X : Type) [TopologicalSpace X] where
  C : Pack (Index X)
  R : ℕ → Report (Tape × X)
  V : Question → Bool → ℕ → Set (Tape × X)
  cl : ∀ i a j, IsClopen (V i a j)
  inc : ∀ i a, Monotone (V i a)
  cover : ∀ i a, ⋃ j, V i a j = (R i.1.1).U i.2 a

def survey (C : Pack (Index X)) (R : ℕ → Report (Tape × X)) : Survey X := by
  choose V hc hm he using fun (i : Question) (a : Bool) =>
    clopen_approx ((R i.1.1).opens i.2 a)
  exact ⟨C,R,V,hc,hm,he⟩

namespace Survey
variable (S : Survey X)

def test (i : Question) (a : Bool) (j : ℕ) (z : State X) (m : X) : ℝ :=
  S.C.mass i.1.2 (S.V i a j) (z,m)

theorem test_ct (i a j) :
    Continuous (fun q : State X × X => S.test i a j q.1 q.2) :=
  S.C.mass_ct _ (S.cl i a j)

theorem score (i a j z) : Score (S.test i a j z) := by
  exact ⟨((S.test_ct i a j).comp (continuous_const.prodMk continuous_id)).measurable,
    fun _ => share_nonneg _ _,fun _ => share_le _ _⟩

theorem mono (i a) {j k} (h : j ≤ k) (z m) : S.test i a j z m ≤ S.test i a k z m :=
  share_mono _ fun _ hr => S.inc i a h hr

theorem both (i j z m) : S.test i true j z m + S.test i false j z m ≤ 1 := by
  apply share_add _ (S.C.event_meas (S.cl i false j).isOpen.measurableSet (z,m))
  rw [disjoint_left]
  intro r hr hs
  apply (show true ≠ false by decide)
  apply (S.R i.1.1).unique (n := i.2) (x := (S.C.sample z.1 z.2 r,m))
  · rw [← S.cover i true]
    exact mem_iUnion.mpr ⟨j,hr⟩
  · rw [← S.cover i false]
    exact mem_iUnion.mpr ⟨j,hs⟩

def high (i : Question) (a : Bool) : Set (State X × X) :=
  {q | ∃ j, 7 / 8 < S.test i a j q.1 q.2}

theorem high_open (i a) : IsOpen (S.high i a) := by
  rw [high,setOf_exists]
  exact isOpen_iUnion fun _ => isOpen_lt continuous_const (S.test_ct _ _ _)

def predicts (d : Advice) (z : State X) (m : X) (y : Tape) :=
  ∀ n, (z,m) ∈ S.high (d,n) (y n)

theorem predicts_of_share {k : ℕ} {H : Clopens Tape} {z : State X} {m : X} {y : Tape}
    (h : 7 / 8 < share H {r | (S.R k).Reads (S.C.sample z.1 z.2 r,m) y}) :
    S.predicts (k,H) z m y := by
  intro n
  let i : Question := ((k,H),n)
  have he := S.C.mass_tendsto H (S.inc i (y n)) (z,m)
  rw [S.cover] at he
  have h' : 7 / 8 < S.C.mass H ((S.R i.1.1).U i.2 (y n)) (z,m) :=
    h.trans_le (share_mono H fun _ hr => hr n)
  exact (he.eventually (lt_mem_nhds h')).exists

theorem predicts_meas (d : Advice) :
    MeasurableSet {q : (State X × X) × Tape | S.predicts d q.1.1 q.1.2 q.2} := by
  unfold predicts
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro n
  let A := fun a : Bool => {q : (State X × X) × Tape |
    q.2 n = a ∧ q.1 ∈ S.high (d,n) a}
  have ho : ∀ a, IsOpen (A a) := by
    intro a
    unfold A
    rw [setOf_and]
    have hc : Continuous (fun q : (State X × X) × Tape => q.2 n) :=
      (continuous_apply n).comp continuous_snd
    exact ((isOpen_discrete {a}).preimage hc).inter
      ((S.high_open _ _).preimage continuous_fst)
  convert (isOpen_iUnion ho).measurableSet using 1
  ext q
  simp [A]

#print axioms predicts_of_share
end Survey
end Estimates

end Martin
end
