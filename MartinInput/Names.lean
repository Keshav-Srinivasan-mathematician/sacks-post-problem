-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Freeze
import Cuts

/-! # Parameters and relative continuity

A continuous operation on an arbitrary subspace of tapes can be run
relative to one fixed tape of instructions. A countable product of
closed unit intervals also admits continuous tape names.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200


theorem subspace_code {D : Set Tape} {f : D → Tape} (hf : Continuous f) :
    ∃ a, ∀ x : D, degree (f x) ≤ degree (weave a x.val) := by
  apply code_of_clauses Subtype.val f
  intro x n
  have ho := (isOpen_discrete {f x n}).preimage ((continuous_apply n).comp hf)
  obtain ⟨S,hs,he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp ho
  have hm : x.val ∈ S := (Set.ext_iff.mp he x).mpr rfl
  have hmem := hs.mem_nhds hm
  simp only [nhds_pi,Filter.mem_pi'] at hmem
  obtain ⟨s,U,hu,hsub⟩ := hmem
  refine ⟨s.toList.map (fun i => (i,x.val i)),?_,?_⟩
  · intro u h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro y hy
    apply (Set.ext_iff.mp he y).mp
    apply hsub (a := y.val)
    intro i hi
    have e : y.val i = x.val i :=
      Option.some.inj (hy _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩))
    rw [e]
    exact mem_of_mem_nhds (hu i)

theorem partial_high {D : Set Tape} {f : D → Tape} (hf : Continuous f) :
    Cone fun x => ∀ y : D, degree y.val ≤ degree x → degree (f y) ≤ degree x := by
  obtain ⟨a,ha⟩ := subspace_code hf
  exact ⟨a,fun _ h y hy => (ha y).trans (merge h hy)⟩

namespace Estimates
open Cuts

abbrev Box (J : Type) := J → UnitInt

theorem box_names (J : Type) [Countable J] :
    ∃ e : Tape → Box J, Continuous e ∧ Function.Surjective e := by
  obtain ⟨d,r,_,hr,he⟩ := Mark.names (J × ℕ)
  let e := fun x : Tape => fun j : J =>
    (⟨cut coin (fun n => r x (j,n)),cut_mem _ _⟩ : UnitInt)
  refine ⟨e,continuous_pi fun j =>
    ((cut_ct coin).comp (continuous_pi fun n => (continuous_apply (j,n)).comp hr)).subtype_mk _,?_⟩
  intro p
  choose u hu using fun j => (distribution coin (p j).property).2
  let a := fun z : J × ℕ => u z.1 z.2
  refine ⟨d a,funext fun j => Subtype.ext ?_⟩
  change cut coin (fun n => r (d a) (j,n)) = _
  rw [he]
  exact hu j

structure Pack (J : Type) where
  code : Cube (J × ℚ) → Tape
  read : Tape → Cube (J × ℚ)
  code_ct : Continuous code
  read_ct : Continuous read
  read_code : ∀ v, read (code v) = v

theorem has_pack (J : Type) [Countable J] : Nonempty (Pack J) := by
  obtain ⟨d,r,hd,hr,he⟩ := Mark.names (J × ℚ)
  exact ⟨⟨d,r,hd,hr,he⟩⟩

variable {J : Type}

def offset (p : Box J) (r : Tape) (j : J) := (p j).val - cut coin r

def comparisons (p : Box J) (r : Tape) : Cube (J × ℚ) :=
  fun z => flag ((z.2:ℝ) < offset p r z.1)

def Clean (p : Box J) (r : Tape) := ∀ j (a : ℚ), (a:ℝ) ≠ offset p r j

theorem clean_ae [Countable J] (p : Box J) : ∀ᵐ r ∂coin, Clean p r := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro a
  rw [ae_iff]
  apply measure_mono_null _ (fiber_null coin ((p j).val - (a:ℝ)))
  intro r hr
  have he : (a:ℝ) = (p j).val - cut coin r := not_not.mp hr
  change cut coin r = _
  linarith

theorem offset_ct (j : J) : Continuous (fun z : Box J × Tape => offset z.1 z.2 j) :=
  (continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)).sub
    ((cut_ct _).comp continuous_snd)

theorem comparisons_ct {p : Box J} {r} (h : Clean p r) :
    ContinuousAt (fun z : Box J × Tape => comparisons z.1 z.2) (p,r) := by
  apply continuousAt_pi.mpr
  rintro ⟨j,a⟩
  have hc := (offset_ct j).continuousAt (x := (p,r))
  rcases lt_or_gt_of_ne (h j a) with hl|hl
  · apply (continuousAt_const (y := true)).congr
    filter_upwards [(continuousAt_const (y := (a:ℝ))).eventually_lt hc hl] with z hz
    simp [comparisons,flag,hz]
  · apply (continuousAt_const (y := false)).congr
    filter_upwards [hc.eventually_lt (continuousAt_const (y := (a:ℝ))) hl] with z hz
    simp [comparisons,flag,hz.not_gt]

theorem comparisons_meas [Countable J] : Measurable (fun z : Box J × Tape => comparisons z.1 z.2) := by
  apply measurable_pi_lambda
  rintro ⟨j,a⟩
  apply measurable_to_bool
  rw [show (fun z : Box J × Tape => comparisons z.1 z.2 (j,a)) ⁻¹' {true} =
      {z | (a:ℝ) < offset z.1 z.2 j} by ext; simp [comparisons,flag]]
  exact ((measurableSet_lt measurable_const (offset_ct j).measurable))

#print axioms box_names
#print axioms comparisons_ct
end Estimates

end Martin
end
