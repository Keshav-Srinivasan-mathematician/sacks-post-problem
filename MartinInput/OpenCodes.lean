-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Regressive

/-! # Parametrized open codes on a cone

A bit of the code activates a basic open. Repetition lets the code of
a section vary *continuously* with the parameter. Since a continuous
operation is computed with one fixed additional tape, an arbitrary
fixed construction with jointly open membership gives relative open
codes at all sufficiently high degrees.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace OpenCodes
open Cyl

variable {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]

abbrev Index (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] :=
  ℕ × ↥(countableBasis Y)

def number (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] : Index Y → ℕ :=
  (Countable.exists_injective_nat (Index Y)).choose

theorem number_inj : Function.Injective (number Y) :=
  (Countable.exists_injective_nat (Index Y)).choose_spec

def active (z : O) : Set Y :=
  {y | ∃ i : Index Y, z (number Y i) = some true ∧ y ∈ i.2.val}

def opened (c : Tape) : Set Y := active (given c)
def closed (c : Tape) : Set Y := (opened c)ᶜ

theorem active_open {X : Type} [TopologicalSpace X] {z : X → O}
    (hz : ∀ n, IsOpen {x | z x n = some true}) :
    IsOpen {p : X × Y | p.2 ∈ active (z p.1)} := by
  change IsOpen {p : X × Y | ∃ i : Index Y, z p.1 (number Y i) = some true ∧ p.2 ∈ i.2.val}
  rw [setOf_exists]
  exact isOpen_iUnion fun i : Index Y => (hz (number Y i)).prod (isOpen_of_mem_countableBasis i.2.property)

theorem joint_open : IsOpen {p : Tape × Y | p.2 ∈ opened p.1} := by
  apply active_open
  intro n
  simp only [given,Option.some.injEq]
  exact (continuous_discrete_rng.mp
    (show Continuous (fun c : Tape => c n) from continuous_apply _)) true

theorem joint_closed : IsClosed {p : Tape × Y | p.2 ∈ closed p.1} :=
  joint_open.isClosed_compl

theorem isOpen_opened (c : Tape) : IsOpen (opened c : Set Y) :=
  joint_open.preimage (show Continuous (fun y : Y => (c,y)) from
    continuous_const.prodMk continuous_id)

theorem isClosed_closed (c : Tape) : IsClosed (closed c : Set Y) :=
  (isOpen_opened _).isClosed_compl

def encode (S : Set (Tape × Y)) (x : Tape) : Tape :=
  Function.extend (number Y)
    (fun i : Index Y => flag (cell i.1 x ×ˢ i.2.val ⊆ S)) (fun _ => false)

theorem encode_ct (S : Set (Tape × Y)) : Continuous (encode S) := by
  apply continuous_pi
  intro n
  by_cases h : ∃ i, number Y i = n
  · obtain ⟨i,rfl⟩ := h
    simp only [encode,number_inj.extend_apply]
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := flag (cell i.1 x ×ˢ i.2.val ⊆ S))).congr_of_eventuallyEq
    filter_upwards [(cell_open i.1 x).mem_nhds (mem _ _)] with y hy
    rw [Cyl.eq hy]
  · simp only [encode,Function.extend_apply' _ _ n h]
    exact continuous_const

theorem encode_eq {S : Set (Tape × Y)} (hs : IsOpen S) (x) :
    opened (encode S x) = {y | (x,y) ∈ S} := by
  ext y
  simp only [opened,active,mem_setOf_eq,given,encode,number_inj.extend_apply,
    Option.some.injEq,flag_true]
  constructor
  · rintro ⟨i,hi,hy⟩
    exact hi ⟨mem _ _,hy⟩
  · intro h
    obtain ⟨u,v,hu,hv,hx,hy,hsub⟩ := isOpen_prod_iff.mp hs x y h
    obtain ⟨n,_,hn⟩ := (Stream'.Discrete.hasBasis_principalOpen' 0 x).mem_iff.mp (hu.mem_nhds hx)
    obtain ⟨B,hB,hy',hB'⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hv
    refine ⟨(n,⟨B,hB⟩),?_,hy'⟩
    exact fun p hp => hsub ⟨hn ((Stream'.Discrete.principalOpen_restrict _ _ _).mpr hp.1),
      hB' hp.2⟩

theorem closed_eq {S : Set (Tape × Y)} (hs : IsClosed S) (x) :
    closed (encode Sᶜ x) = {y | (x,y) ∈ S} := by
  rw [closed,encode_eq hs.isOpen_compl]
  ext y
  simp

theorem high_sections {S : Set (Tape × Y)} (hs : IsOpen S) :
    Cone fun v => ∀ x, degree x ≤ degree v →
      ∃ c, degree c ≤ degree v ∧ opened c = {y | (x,y) ∈ S} := by
  obtain ⟨z,hz⟩ := continuous_code (encode_ct S)
  exact ⟨z,fun v hv x hx => ⟨_,(hz x).trans (merge hv hx),encode_eq hs x⟩⟩

theorem high_closed_sections {S : Set (Tape × Y)} (hs : IsClosed S) :
    Cone fun v => ∀ x, degree x ≤ degree v →
      ∃ c, degree c ≤ degree v ∧ closed c = {y | (x,y) ∈ S} := by
  obtain ⟨z,hz⟩ := continuous_code (encode_ct Sᶜ)
  exact ⟨z,fun v hv x hx => ⟨_,(hz x).trans (merge hv hx),closed_eq hs x⟩⟩

theorem joint_machine (i : ℕ) :
    IsOpen {p : Tape × Y | p.2 ∈ active (machines i (given p.1))} :=
  active_open fun n => positive_open (machines_eff i) (n,true)

/-- Uniformly cap the measure of open sections, without removing any point
from a section which already meets the bound. -/
def inner (S : Set (Tape × Y)) (x : Tape) (n : ℕ) : Set Y :=
  {y | ∀ w ∈ cell n x, (w,y) ∈ S}

omit [SecondCountableTopology Y] [TopologicalSpace Y] in
theorem inner_mono (S : Set (Tape × Y)) (x) : Monotone (inner S x) :=
  fun _ _ h _ hy w hw => hy w (sub h (mem _ _) hw)

omit [SecondCountableTopology Y] in
theorem inner_open {S : Set (Tape × Y)} (hs : IsOpen S) (x n) : IsOpen (inner S x n) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  have h : cell n x ×ˢ {y} ⊆ S := by
    rintro ⟨w,y'⟩ ⟨hw,he⟩
    simp only [mem_singleton_iff] at he
    exact he ▸ hy w hw
  obtain ⟨u,v,_,hv,hu,hy',h'⟩ := generalized_tube_lemma
    (cell_clopen n x).isClosed.isCompact isCompact_singleton hs h
  exact ⟨v,fun z hz w hw => h' ⟨hu hw,hz⟩,hv,hy' rfl⟩

section
variable [MeasurableSpace Y] (μ : Measure Y) (b : ℝ≥0∞) (S : Set (Tape × Y))

def clip : Set (Tape × Y) :=
  {p | ∃ n, μ (inner S p.1 n) ≤ b ∧ p.2 ∈ inner S p.1 n}

omit [SecondCountableTopology Y] in
theorem clip_open (hs : IsOpen S) : IsOpen (clip μ b S) := by
  apply isOpen_prod_iff.mpr
  rintro x y ⟨n,hn,hy⟩
  refine ⟨cell n x,inner S x n,cell_open _ _,inner_open hs _ _,mem _ _,hy,?_⟩
  rintro ⟨w,z⟩ ⟨hw,hz⟩
  have he : inner S w n = inner S x n := by unfold inner; rw [Cyl.eq hw]
  exact ⟨n,he.symm ▸ hn,he.symm ▸ hz⟩

omit [SecondCountableTopology Y] [TopologicalSpace Y] in
theorem clip_bound (x : Tape) : μ {y | (x,y) ∈ clip μ b S} ≤ b := by
  let I := {n : ℕ // μ (inner S x n) ≤ b}
  have he : {y | (x,y) ∈ clip μ b S} = ⋃ n : I, inner S x n := by
    ext y
    exact ⟨fun ⟨n,h,hy⟩ => mem_iUnion.mpr ⟨⟨n,h⟩,hy⟩,fun hy => by
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      exact ⟨n,n.property,hn⟩⟩
  have hd : Directed (· ⊆ ·) (fun n : I => inner S x n.val) := by
    intro i j
    rcases le_total i.val j.val with h|h
    · exact ⟨j,inner_mono _ _ h,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,inner_mono _ _ h⟩
  rw [he,hd.measure_iUnion]
  exact iSup_le fun n => n.property

omit [SecondCountableTopology Y] in
theorem clip_keep (hs : IsOpen S) {x y} (hx : μ {y | (x,y) ∈ S} ≤ b) (hy : (x,y) ∈ S) :
    (x,y) ∈ clip μ b S := by
  have h : IsOpen {w | (w,y) ∈ S} := hs.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨n,_,hn⟩ := (Stream'.Discrete.hasBasis_principalOpen' 0 x).mem_iff.mp (h.mem_nhds hy)
  refine ⟨n,(measure_mono ?_).trans hx,fun w hw =>
    hn ((Stream'.Discrete.principalOpen_restrict _ _ _).mpr hw)⟩
  exact fun _ hz => hz x (mem _ _)

end

end OpenCodes

end Martin
end
