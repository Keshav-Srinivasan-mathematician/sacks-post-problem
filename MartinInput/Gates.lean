-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Degrees
import Mathlib.SetTheory.Ordinal.Basic

/-! # Countable well-ordered open gates for Borel functions

A gate is true on an open condition in the input and the truth values
of the strictly preceding gates. Complement is implemented by testing
a false value at one earlier gate. Countable unions use the ordered sum
of the input circuits followed by one open disjunction.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Gates
variable {I J : Type} [LinearOrder I] [LinearOrder J]

def prior (v : Tape → Cube I) (i : I) (x : Tape) : Cube (Iio i) :=
  fun j => v x j

def OpenAt (v : Tape → Cube I) (i : I) :=
  ∃ U : Set (Tape × Cube (Iio i)), IsOpen U ∧
    ∀ x, v x i = true ↔ (x,prior v i x) ∈ U

theorem reindex {v : Tape → Cube I} {w : Tape → Cube J} {e : I → J} (h : StrictMono e)
    (he : ∀ x j, w x (e j) = v x j) (i : I) (hi : OpenAt v i) : OpenAt w (e i) := by
  obtain ⟨U,hu,hx⟩ := hi
  let p := fun z : Cube (Iio (e i)) => fun j : Iio i => z ⟨e j,h j.property⟩
  have hp : Continuous p := continuous_pi fun _ => continuous_apply _
  refine ⟨_,hu.preimage (continuous_fst.prodMk (hp.comp continuous_snd)),fun x => ?_⟩
  change w x (e i) = true ↔ (x,p (prior w (e i) x)) ∈ U
  rw [he,hx,show p (prior w (e i) x) = prior v i x from funext fun j => he x j]

structure Board where
  ι : Type
  [ct : Countable ι]
  [ord : LinearOrder ι]
  [wf : WellFoundedLT ι]
  v : Tape → Cube ι
  gate : ∀ i, OpenAt v i

attribute [instance] Board.ct Board.ord Board.wf

def Describes (E : Set Tape) :=
  ∃ B : Board, ∃ i, ∀ x, B.v x i = true ↔ x ∈ E

theorem basic {E : Set Tape} (he : IsOpen E) : Describes E := by
  let v := fun x : Tape => fun _ : Fin 1 => flag (x ∈ E)
  have h : ∀ i, OpenAt v i := fun _ => ⟨_,he.preimage continuous_fst,
    fun x => by simp [v,flag]⟩
  exact ⟨⟨Fin 1,v,h⟩,0,fun x => by change flag (x ∈ E) = true ↔ _; simp [flag]⟩

theorem append (B : Board) {E : Set Tape} {U : Set (Tape × Cube B.ι)} (hu : IsOpen U)
    (he : ∀ x, x ∈ E ↔ (x,B.v x) ∈ U) : Describes E := by
  let w := fun x : Tape => fun i : WithTop B.ι =>
    WithTop.recTopCoe (C := fun _ => Bool) (flag (x ∈ E)) (B.v x) i
  have hw : ∀ i, OpenAt w i := by
    intro i
    induction i using WithTop.recTopCoe with
    | top =>
      let e := fun j : B.ι => (⟨↑j,WithTop.coe_lt_top j⟩ : Iio (⊤ : WithTop B.ι))
      let p := fun z : Cube (Iio (⊤ : WithTop B.ι)) => fun j => z (e j)
      have hp : Continuous p := continuous_pi fun _ => continuous_apply _
      refine ⟨_,hu.preimage (continuous_fst.prodMk (hp.comp continuous_snd)),fun x => ?_⟩
      change flag (x ∈ E) = true ↔ (x,B.v x) ∈ U
      simp [flag,he]
    | coe j =>
      exact reindex (e := fun j : B.ι => (↑j : WithTop B.ι))
        (fun _ _ h => WithTop.coe_lt_coe.mpr h) (fun _ _ => rfl) _ (B.gate j)
  exact ⟨⟨WithTop B.ι,w,hw⟩,⊤,fun x => by
    change flag (x ∈ E) = true ↔ _
    simp [flag]⟩

theorem complement {E} (h : Describes E) : Describes Eᶜ := by
  obtain ⟨B,i,hi⟩ := h
  apply append B (U := {q | q.2 i = false})
    ((isOpen_discrete {false}).preimage (show Continuous (fun q : Tape × Cube B.ι => q.2 i) by fun_prop))
  intro x
  simp [← hi]

structure Index (B : ℕ → Board) where
  n : ℕ
  j : (B n).ι

namespace Index
variable {B : ℕ → Board}

def rank (i : Index B) : ℕ ×ₗ Ordinal.{0} :=
  toLex (i.n,Ordinal.typein ((· < ·) : (B i.n).ι → (B i.n).ι → Prop) i.j)

theorem inj : Function.Injective (rank (B := B)) := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  have he : n = m := congrArg (fun p => (ofLex p).1) h
  subst m
  have hj : i = j := Ordinal.typein_injective ((· < ·) : (B n).ι → (B n).ι → Prop)
    (congrArg (fun p => (ofLex p).2) h)
  rw [hj]

instance : LinearOrder (Index B) := LinearOrder.lift' rank inj
instance : WellFoundedLT (Index B) := ⟨InvImage.wf rank wellFounded_lt⟩

instance : Countable (Index B) := by
  let e := fun i : Index B => (⟨i.n,i.j⟩ : Σ n, (B n).ι)
  have h : Function.Injective e := by
    rintro ⟨n,j⟩ ⟨m,k⟩ h
    cases h
    rfl
  exact h.countable

theorem inc (n : ℕ) : StrictMono (fun i => (⟨n,i⟩ : Index B)) := by
  intro i j h
  change rank (⟨n,i⟩ : Index B) < rank (⟨n,j⟩ : Index B)
  exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,(Ordinal.typein_lt_typein _).mpr h⟩)

end Index

def assemble (B : ℕ → Board) : Board where
  ι := Index B
  v := fun x i => (B i.n).v x i.j
  gate := by
    rintro ⟨n,j⟩
    exact reindex (Index.inc n) (fun _ _ => rfl) _ ((B n).gate j)

theorem union {E : ℕ → Set Tape} (h : ∀ n, Describes (E n)) : Describes (⋃ n, E n) := by
  choose B i hi using h
  let P := assemble B
  let a := fun n => (⟨n,i n⟩ : Index B)
  let U := {q : Tape × Cube P.ι | ∃ n, q.2 (a n) = true}
  have hu : IsOpen U := by
    rw [show U = ⋃ n, {q : Tape × Cube P.ι | q.2 (a n) = true} by ext; simp [U]]
    exact isOpen_iUnion fun n =>
      (isOpen_discrete {true}).preimage (show Continuous (fun q : Tape × Cube P.ι => q.2 (a n)) by fun_prop)
  apply append P hu
  intro x
  change x ∈ ⋃ n, E n ↔ ∃ n, (B n).v x (i n) = true
  simp [hi]

theorem borel {E : Set Tape} (h : MeasurableSet E) : Describes E := by
  rw [BorelSpace.measurable_eq (α := Tape)] at h
  change MeasurableSpace.GenerateMeasurable {U : Set Tape | IsOpen U} E at h
  induction h with
  | basic _ he => exact basic he
  | empty => exact basic isOpen_empty
  | compl _ _ ih => exact complement ih
  | iUnion _ _ ih => exact union ih

theorem represent {f : Tape → Tape} (hf : Measurable f) :
    ∃ B : Board, ∃ out : ℕ → B.ι, ∀ x n, B.v x (out n) = f x n := by
  choose B i hi using fun n => borel (((measurable_pi_apply n).comp hf)
    (measurableSet_singleton true))
  refine ⟨assemble B,fun n => (⟨n,i n⟩ : Index B),fun x n => ?_⟩
  have h : (B n).v x (i n) = true ↔ f x n = true := hi n x
  exact Bool.eq_iff_iff.mpr h

#print axioms represent
end Gates

end Martin
end
