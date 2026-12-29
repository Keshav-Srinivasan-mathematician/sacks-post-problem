-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec
import Mathlib.Tactic.FunProp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Abel
import Mathlib.Computability.TuringDegree

/-!
# A local dichotomy for Turing-invariant maps

Standalone companion to the research note on Martin's conjecture and random
joins. The theorem is local. There is no claim of a formalization of
determinacy or of a resolution of either part of the conjecture.

Tested with Lean v4.21.0 and mathlib v4.21.0
(308445d7985027f538e281e18df29ca16ede2ba3).
In a project with that mathlib version run "lake env lean Local.lean".

## Reading guide

* The main theorem is RandomJoin.local_martin at the end. Its types and
  definitions use only mathlib. The characteristic function of a real is
  a total oracle returning 0 or 1. Reals use fair product probability.
* MartinArchiveChecks contains the needed portions of the earlier Sacks Post
  verification. They establish finite clopen lookup, the initial expansion
  on a finite set of coordinates, compilation of finite oracle tests, and
  agreement of the test model with mathlib's Turing reducibility.
* RandomJoin.Affine.walk_bound proves the variance estimate for the auxiliary
  two tapes. RandomJoin.Matrix.step_gap transfers it to the matrix space.
* Matrix.probe_ok evaluates primitive recursive words that test a guessed bit.
  Vote.pad_all and Vote.words handle a variable number of branches. The
  computation is simultaneous for every word with both endpoints in one
  large set, as proved in Matrix.uniform.
* Matrix.decoding shows that failure to compute the base forces the
  output to agree on pairs in the large set related by certain row additions.
* Tables.backward handles the inverse of a computable injection given
  by finite tests. Tables.stable_both proves degree preservation for the
  actions in the two coordinate systems. Axes.combine proves that the
  constraints on the two independent axes force an atom.
* LocalLaw.zero_one and LocalLaw.constant_iff identify the atomic alternative.
  The final command prints the axioms used by the kernel.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MartinArchiveChecks

section MartinArchiveChecksPart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem increasing_limit {E : ℕ → Set X} (hm : Monotone E) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋃ n, E n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, E n))).comp
    (tendsto_measure_iUnion_atTop hm)

/-- Countably many errors, with explicit summable majorants. -/
theorem union_bound {E : ℕ → Set X} {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ n, μ.real (E n) ≤ f n) (hs : HasSum f a) :
    μ.real (⋃ n, E n) ≤ a := by
  let P := fun k => ⋃ i ∈ Finset.range k, E i
  have hm : Monotone P := by
    intro i j hij x hx
    obtain ⟨n,hn,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.range_mono hij hn, hx⟩
  have he : (⋃ k, P k) = ⋃ n, E n := by
    ext x
    constructor
    · intro h0
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h0
      obtain ⟨n,_,hn⟩ := Set.mem_iUnion₂.mp hk
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    · intro h0
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h0
      exact Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion₂.mpr ⟨n,by simp,hn⟩⟩
  rw [← he]
  apply le_of_tendsto_of_tendsto (increasing_limit hm) hs.tendsto_sum_nat
  exact Eventually.of_forall fun k =>
    (measureReal_biUnion_finset_le (Finset.range k) E).trans (Finset.sum_le_sum fun i _ => h i)

section Branches
variable {I : Type*} [Fintype I]

def hits (S : I → X → X) (E : Set X) (x : X) : Finset I :=
  Finset.univ.filter fun i => S i x ∈ E

@[simp] theorem mem_hits {S : I → X → X} {E : Set X} {x : X} {i : I} :
    i ∈ hits S E x ↔ S i x ∈ E := by simp [hits]

def many (S : I → X → X) (r : ℕ) (E : Set X) : Set X :=
  {x | r ≤ (hits S E x).card}

theorem measurable_many {S : I → X → X} (hs : ∀ i, Measurable (S i))
    (r : ℕ) {E : Set X} (he : MeasurableSet E) : MeasurableSet (many S r E) := by
  have hEq : many S r E = ⋃ J : Finset I, ⋃ (_ : r ≤ J.card), ⋂ i ∈ J, S i ⁻¹' E := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion₂.mpr ⟨hits S E x, hx, Set.mem_iInter₂.mpr
        (fun _ hi => mem_hits.mp hi)⟩
    · intro hx
      obtain ⟨J,hJ,hx⟩ := Set.mem_iUnion₂.mp hx
      exact hJ.trans (Finset.card_le_card (show J ⊆ hits S E x from
        fun i hi => mem_hits.mpr (Set.mem_iInter₂.mp hx i hi)))
  rw [hEq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => he.preimage (hs i)

theorem many_mono {S : I → X → X} {r t : ℕ} {E F : Set X}
    (hr : t ≤ r) (h : E ⊆ F) : many S r E ⊆ many S t F := by
  intro x hx
  exact hr.trans (le_trans hx (Finset.card_le_card (show hits S E x ⊆ hits S F x from
    fun _ hi => mem_hits.mpr (h (mem_hits.mp hi)))))

/-- The threshold operation preserves increasing unions by finite branching. -/
theorem many_union {S : I → X → X} {E : ℕ → Set X} (hm : Monotone E)
    (r : ℕ) : many S r (⋃ n, E n) ⊆ ⋃ n, many S r (E n) := by
  intro x hx
  let J := hits S (⋃ n, E n) x
  have ch : ∀ i : I, ∃ n : ℕ, i ∈ J → S i x ∈ E n := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (mem_hits.mp hi)
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose f hf using ch
  refine Set.mem_iUnion.mpr ⟨J.sup f, le_trans (show r ≤ J.card from hx) ?_⟩
  apply Finset.card_le_card
  intro i hi
  exact mem_hits.mpr (hm (Finset.le_sup (f := f) hi) (hf i hi))
end Branches

section Uniformity
variable {I L : Type*} [Fintype I]

def act (T : L → X → X) : List L → X → X
  | [] => id
  | s :: w => (act T w) ∘ T s

theorem preserves_act {T : L → X → X}
    (ht : ∀ s, MeasurePreserving (T s) μ μ) (w : List L) :
    MeasurePreserving (act T w) μ μ := by
  induction w with
  | nil => exact MeasurePreserving.id μ
  | cons s w ih => exact ih.comp (ht s)

theorem act_commutes {T : L → X → X} {S : I → X → X}
    (hc : ∀ s i x, T s (S i x) = S i (T s x)) (w : List L) (i : I) (x : X) :
    act T w (S i x) = S i (act T w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => simp only [act, Function.comp_apply, hc, ih]

variable {T : L → X → X}

def pad (e : L) (w : List L) : ℕ → List L
  | 0 => w
  | n+1 => e :: pad e w n

theorem act_pad {e : L} (he : T e = id) (w : List L) (n : ℕ) :
    act T (pad e w n) = act T w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad, act, he, ih]

def runWord {Y : Type*} (Q : L → I → Y → Y) (R : I → Y → Y) (vote : (I → Y) → Y) :
    List L → Y → Y
  | [] => id
  | s :: w => fun p => vote fun i => R i (runWord Q R vote w (Q s i p))

end Uniformity
end MartinArchiveChecksPart

abbrev Tape := ℕ → Bool

abbrev UnitInt := Set.Icc (0 : ℝ) 1

/-! ## A majority on partial answer streams -/
abbrev Stream := ℕ → Option Bool
def full (z : Tape) : Stream := fun j => some (z j)
def supporters {I : Type*} [Fintype I] (v : I → Stream) (j : ℕ) (b : Bool) :=
  Finset.univ.filter fun i => v i j = some b

section Clopen
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
   [SecondCountableTopology Y] [TotallyDisconnectedSpace Y]
   [MeasurableSpace Y] [BorelSpace Y]

theorem clopens_generate :
    (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom {E : Set Y | IsClopen E} :=
  (BorelSpace.measurable_eq (α := Y)).trans isTopologicalBasis_isClopen.borel_eq_generateFrom

theorem equal_on_clopens {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ E, IsClopen E → μ.real E = ν.real E) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion {E : Set Y | IsClopen E}
    (fun _ => univ) clopens_generate ?_ (Set.iUnion_const (ι := ℕ) Set.univ) (fun _ => isClopen_univ)
    (fun _ => measure_ne_top _ _) ?_
  · intro i hi j hj _
    exact IsClopen.inter hi hj
  · intro E hE
    have e := congrArg ENNReal.ofReal (he E hE)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_toReal (measure_ne_top ν _)] using e
end Clopen

section Lookup
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop] [μ.OuterRegular]

theorem clopen_error {E : Set X} (he : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set X, IsClopen C ∧ μ.real (symmDiff E C) ≤ ε := by
  have hp := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨K,hke,hk,hkm⟩ := he.exists_isCompact_diff_lt (measure_ne_top μ E) hp
  obtain ⟨U,heu,hu,_,hum⟩ := he.exists_isOpen_diff_lt (measure_ne_top μ E) hp
  choose B hB using fun x : K =>
    compact_exists_isClopen_in_isOpen hu (heu (hke x.property))
  have hsk : K ⊆ ⋃ x, B x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(hB ⟨x,hx⟩).2.1⟩
  obtain ⟨F,hf⟩ := hk.elim_finite_subcover B (fun x => (hB x).1.isOpen) hsk
  let C := ⋃ x ∈ F, B x
  have hcu : C ⊆ U := Set.iUnion₂_subset_iff.mpr (fun x _ => (hB x).2.2)
  refine ⟨C,isClopen_biUnion_finset (fun i _ => (hB i).1),?_⟩
  have hs : symmDiff E C ⊆ (E \ K) ∪ (U \ E) := by
    rw [Set.symmDiff_def]
    rintro x (⟨hx,hc⟩ | ⟨hx,he⟩)
    · exact Or.inl ⟨hx, fun h => hc (hf h)⟩
    · exact Or.inr ⟨hcu hx,he⟩
  have h1 : μ.real (E \ K) < ε/2 := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mp hkm
  have h2 : μ.real (U \ E) < ε/2 := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mp hum
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  linarith

def lookup (n : ℕ) (C : ℕ → Set X) (x : X) : ℕ :=
  let J := (Finset.range n).filter (fun i => x ∈ C i)
  if h : J.Nonempty then J.min' h else 0

/-- Only C 0 through C (n-1) are inspected by the table. -/
theorem finite_lookup (E : ℕ → Set X) (hm : ∀ i, MeasurableSet (E i))
    (ht : ∀ x, ∃ i, x ∈ E i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (C : ℕ → Set X) (U : Set X), (∀ i, IsClopen (C i)) ∧
      MeasurableSet U ∧ μ.real U ≤ ε ∧ ∀ x ∉ U, x ∈ E (lookup n C x) := by
  let G := fun n => ⋃ i ∈ Finset.range n, E i
  have mono : Monotone G := by
    intro i j hij x hx
    obtain ⟨t,ht,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨t, Finset.range_mono hij ht, hx⟩
  have hg : (⋃ n, G n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := ht x
    exact Set.mem_iUnion.mpr ⟨i+1, Set.mem_iUnion₂.mpr ⟨i,by simp,hi⟩⟩
  have htend := increasing_limit (μ := μ) mono
  rw [hg,measureReal_univ_eq_one] at htend
  obtain ⟨n,hn⟩ := (htend.eventually (Ioi_mem_nhds (by linarith : 1 - ε/2 < 1))).exists
  have hgm : MeasurableSet (G n) := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have hgc : μ.real (G n)ᶜ < ε/2 := by
    rw [measureReal_compl hgm,measureReal_univ_eq_one]
    change 1-ε/2 < μ.real (G n) at hn
    linarith
  choose C hC using fun i => clopen_error (μ := μ) (hm i)
    (show 0 < ε/4 * (1/2)^i by positivity)
  let B := ⋃ i, symmDiff (E i) (C i)
  have hb : μ.real B ≤ ε/2 := by
    apply (union_bound (fun i => (hC i).2) ((hasSum_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)).trans
    exact le_of_eq (by ring)
  have hbm : MeasurableSet B := MeasurableSet.iUnion fun i =>
    (hm i).symmDiff (hC i).1.isOpen.measurableSet
  refine ⟨n,C,(G n)ᶜ ∪ B,fun i => (hC i).1,hgm.compl.union hbm,?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    linarith
  · intro x hx
    have hxg : x ∈ G n := Classical.byContradiction fun h => hx (Or.inl h)
    have hxB : ∀ i, x ∉ symmDiff (E i) (C i) :=
      fun i h => hx (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩))
    obtain ⟨j,hj,he⟩ := Set.mem_iUnion₂.mp hxg
    have hCj : x ∈ C j := by
      by_contra h
      apply hxB j
      rw [Set.symmDiff_def]
      exact Or.inl ⟨he,h⟩
    let J := (Finset.range n).filter fun i => x ∈ C i
    have hne : J.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hCj⟩⟩
    have hl : lookup n C x = J.min' hne := dif_pos hne
    rw [hl]
    by_contra h
    apply hxB (J.min' hne)
    rw [Set.symmDiff_def]
    exact Or.inr ⟨(Finset.mem_filter.mp (J.min'_mem hne)).2,h⟩

end Lookup

namespace Bits
def coin (p : UnitInt) : Measure Bool :=
  (PMF.bernoulli (ENNReal.ofReal p.val) (by simpa using ENNReal.ofReal_le_ofReal p.property.2)).toMeasure
instance coin_prob (p : UnitInt) : IsProbabilityMeasure (coin p) := by
  unfold coin
  infer_instance

def digit (b : Bool) : ℝ := if b then 1 else 0
def center (p : UnitInt) (b : Bool) := digit b - p.val
def var (p : UnitInt) := p.val * (1 - p.val)

theorem coin_int (p : UnitInt) (f : Bool → ℝ) :
    ∫ b, f b ∂coin p = p.val * f true + (1 - p.val) * f false := by
  have he : ENNReal.ofReal p.val ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal p.property.2
  have hi : Integrable f (coin p) := Integrable.of_finite
  rw [integral_fintype _ hi,Fintype.sum_bool]
  simp only [measureReal_def,coin,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.bernoulli_apply, cond_true,cond_false,ENNReal.toReal_sub_of_le he ENNReal.one_ne_top,
    ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_one, smul_eq_mul]

theorem mean0 (p : UnitInt) : ∫ b, center p b ∂coin p = 0 := by
  rw [coin_int]
  simp [center,digit]
  ring

theorem mean2 (p : UnitInt) : ∫ b, center p b * center p b ∂coin p = var p := by
  rw [coin_int]
  simp [center,digit,var]
  ring

variable {I : Type*}
abbrev Space (I : Type*) := I → Bool
def law (p : I → UnitInt) : Measure (Space I) := Measure.infinitePi fun i => coin (p i)
instance law_prob (p : I → UnitInt) : IsProbabilityMeasure (law p) := by
  unfold law
  infer_instance

theorem independent (p : I → UnitInt) (s : Finset I) (f : I → Bool → ℝ) :
    (∫ x, ∏ i ∈ s, f i (x i) ∂law p) = ∏ i ∈ s, ∫ b, f i b ∂coin (p i) := by
  let g := fun y : s → Bool => ∏ i : s, f i (y i)
  have hg : Measurable g := measurable_of_finite _
  have h1 := integral_restrict_infinitePi (fun i => coin (p i)) (s := s) hg.aestronglyMeasurable
  have eq : ∀ x : Space I, g (s.restrict x) = ∏ i ∈ s, f i (x i) := by
    intro x
    change (∏ i : s, f i.val (x i.val)) = _
    rw [Finset.univ_eq_attach,Finset.prod_attach s (fun i => f i (x i))]
  simp_rw [eq] at h1
  apply h1.trans
  unfold g
  rw [integral_fintype_prod_eq_prod s (fun i : s => f i.val),Finset.univ_eq_attach,
    Finset.prod_attach s (fun i => ∫ b, f i b ∂coin (p i))]

def chi (p : I → UnitInt) (s : Finset I) (x : Space I) : ℝ :=
  ∏ i ∈ s, center (p i) (x i)
def weight (p : I → UnitInt) (s : Finset I) := ∏ i ∈ s, var (p i)

theorem weight_nonneg (p : I → UnitInt) (s : Finset I) : 0 ≤ weight p s :=
  Finset.prod_nonneg fun i _ => mul_nonneg (p i).property.1 (sub_nonneg.mpr (p i).property.2)

theorem chi_cont (p : I → UnitInt) (s : Finset I) : Continuous (chi p s) :=
  continuous_finset_prod _ fun i _ => (continuous_of_discreteTopology (f := center (p i))).comp
    (continuous_apply i)

theorem chi_int [Countable I] (p : I → UnitInt) (s : Finset I) : Integrable (chi p s) (law p) :=
  (chi_cont p s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem chi_mean (p : I → UnitInt) (s : Finset I) (hs : s ≠ ∅) :
    ∫ x, chi p s x ∂law p = 0 := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  exact (independent p s (fun i => center (p i))).trans (Finset.prod_eq_zero hi (mean0 _))

theorem chi_cross (p : I → UnitInt) (s t : Finset I) :
    (∫ x, chi p s x * chi p t x ∂law p) = if s = t then weight p s else 0 := by
  by_cases he : s = t
  · subst t
    simp only [chi,← Finset.prod_mul_distrib, if_true]
    rw [independent p s (fun i b => center (p i) b * center (p i) b)]
    exact Finset.prod_congr rfl fun i _ => mean2 _
  rw [if_neg he]
  let u := s ∪ t
  let v := fun (a : Finset I) (i : I) (b : Bool) => if i ∈ a then center (p i) b else 1
  have eq : ∀ a : Finset I, a ⊆ u → ∀ x, chi p a x = ∏ i ∈ u, v a i (x i) := by
    intro a ha x
    simp only [chi,v,← Finset.prod_filter,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ha]
  simp_rw [eq s Finset.subset_union_left,eq t Finset.subset_union_right,← Finset.prod_mul_distrib]
  rw [independent p u (fun i b => v s i b * v t i b)]
  obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
    by_contra! h
    exact he (Finset.ext h)
  by_cases h : i ∈ s
  · have ht : i ∉ t := fun h' => hi (iff_of_true h h')
    apply Finset.prod_eq_zero (i := i) (Finset.mem_union_left _ h)
    simpa [v,h,ht] using mean0 (p i)
  · have ht : i ∈ t := by_contra fun h' => hi (iff_of_false h h')
    apply Finset.prod_eq_zero (i := i) (Finset.mem_union_right _ ht)
    simpa [v,h,ht] using mean0 (p i)

end Bits

namespace Bits
variable {I : Type*}

def depends (f : Space I → ℝ) (s : Finset I) : Prop :=
  ∀ x y : Space I, (∀ i ∈ s, x i = y i) → f x = f y

theorem finite_bits {E : Set (Space I)} (he : IsClopen E) :
    ∃ s : Finset I, ∀ x y : Space I, (∀ i ∈ s, x i = y i) → x ∈ E → y ∈ E := by
  have loc : ∀ x : E, ∃ s : Finset I, ∀ y : Space I, (∀ i ∈ s, y i = x.val i) → y ∈ E := by
    intro x
    have h := he.isOpen.mem_nhds x.property
    simp only [nhds_pi, Filter.mem_pi'] at h
    obtain ⟨s,U,hu,hsub⟩ := h
    refine ⟨s,fun y hy => hsub ?_⟩
    intro i hi
    rw [hy _ hi]
    exact mem_of_mem_nhds (hu i)
  choose s hs using loc
  let B := fun x : E => {y : Space I | ∀ i ∈ s x, y i = x.val i}
  have ho : ∀ x, IsOpen (B x) := by
    intro x
    have eq : B x = ⋂ i ∈ s x, {y : Space I | y i = x.val i} := by ext; simp [B]
    rw [eq]
    exact isOpen_biInter_finset fun i _ =>
      (isOpen_discrete {x.val i}).preimage (f := fun y : Space I => y i) (continuous_apply i)
  have hsub : E ⊆ ⋃ x, B x := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,fun _ _ => rfl⟩
  obtain ⟨F,hF⟩ := he.isClosed.isCompact.elim_finite_subcover B ho hsub
  refine ⟨F.biUnion s,?_⟩
  intro x y hxy hx
  obtain ⟨z,hz,hzx⟩ := Set.mem_iUnion₂.mp (hF hx)
  exact hs z y fun i hi => (hxy i (Finset.mem_biUnion.mpr ⟨z,hz,hi⟩)).symm.trans (hzx i hi)

theorem indicator_depends {E : Set (Space I)} (he : IsClopen E) :
    ∃ s, depends (E.indicator (fun _ => (1:ℝ))) s := by
  obtain ⟨s,h⟩ := finite_bits he
  refine ⟨s,fun x y hxy => ?_⟩
  have heq : x ∈ E ↔ y ∈ E := ⟨h x y hxy,h y x (fun i hi => (hxy i hi).symm)⟩
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (heq.mp hx)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt heq.mpr hx)]

theorem expand_bits (s : Finset I) (f : Space I → ℝ) (hf : depends f s) :
    ∃ c : (I → UnitInt) → Finset I → ℝ,
      (∀ t, Continuous (fun p => c p t)) ∧
      ∀ p x, f x = ∑ t ∈ s.powerset, c p t * chi p t x := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let z : Space I := fun _ => false
    refine ⟨fun _ _ => f z,fun _ => continuous_const,fun p x => ?_⟩
    simpa [chi] using hf x z (by simp)
  | @insert i s hi ih =>
    let g := fun (b : Bool) (x : Space I) => f (Function.update x i b)
    have hg : ∀ b, depends (g b) s := by
      intro b x y h
      apply hf
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|h'
      · simp
      · have hn : k ≠ i := fun he => hi (he ▸ h')
        simp [Function.update_of_ne hn,h k h']
    obtain ⟨c,hc,h0⟩ := ih (g false) (hg false)
    obtain ⟨d,hd,h1⟩ := ih (g true) (hg true)
    let r := fun (p : I → UnitInt) (t : Finset I) =>
      if i ∈ t then d p (t.erase i) - c p (t.erase i)
      else c p t + (d p t - c p t) * (p i).val
    refine ⟨r,?_,?_⟩
    · intro t
      by_cases h : i ∈ t
      · simp only [r,if_pos h]
        exact (hd _).sub (hc _)
      · simp only [r,if_neg h]
        exact (hc _).add (((hd _).sub (hc _)).mul (continuous_subtype_val.comp (continuous_apply i)))
    · intro p x
      have eq : f x = g false x + (g true x - g false x) * digit (x i) := by
        have hh : g (x i) x = f x := by simp [g]
        cases he : x i <;> rw [he] at hh <;> simp [digit,hh]
      rw [eq,h0 p x,h1 p x,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib,
        Finset.sum_powerset_insert hi,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have h : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      have hχ : chi p (insert i t) x = center (p i) (x i) * chi p t x :=
        Finset.prod_insert h
      rw [hχ]
      simp only [r,if_neg h,Finset.mem_insert_self,if_true,Finset.erase_insert h,center]
      ring

variable [Countable I]

theorem mean_constant (p : I → UnitInt) (f : Space I → ℝ)
    {D : Finset (Finset I)} (hd : ∅ ∈ D)
    {c : Finset I → ℝ} (hc : ∀ x, f x = ∑ t ∈ D, c t * chi p t x) :
    ∫ x, f x ∂law p = c ∅ := by
  simp_rw [hc]
  rw [integral_finset_sum D (fun t _ => (chi_int p t).const_mul (c t)),
    Finset.sum_eq_single_of_mem ∅ hd]
  · simp [chi,integral_const]
  · intro t _ ht
    rw [integral_const_mul,chi_mean p t ht,mul_zero]

end Bits

section PrimitivePart
namespace Effective

/-! ## Primitive recursion on finite data -/
attribute [fun_prop] Primrec
attribute [fun_prop] Primrec.const Primrec.id Primrec.comp Primrec.fst Primrec.snd Primrec.pair Primrec.succ Primrec.encode Primrec.decode Primrec.list_range Primrec.list_flatten Primrec.list_length

section Basics
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
@[fun_prop] theorem pcons {f : A → B} {g : A → List B}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x :: g x) :=
  Primrec.list_cons.comp hf hg
@[fun_prop] theorem pappend {f g : A → List B}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x ++ g x) :=
  Primrec.list_append.comp hf hg
@[fun_prop] theorem pmap {f : A → List B} {g : A → B → C}
    (hf : Primrec f) (hg : Primrec fun p : A × B => g p.1 p.2) :
    Primrec (fun x => (f x).map (g x)) := Primrec.list_map hf (.mk hg)
@[fun_prop] theorem pflat {f : A → List B} {g : A → B → List C}
    (hf : Primrec f) (hg : Primrec fun p : A × B => g p.1 p.2) :
    Primrec (fun x => (f x).flatMap (g x)) := Primrec.list_flatMap hf (.mk hg)
@[fun_prop] theorem pfold {f : A → List B} {g : A → C} {h : A → B → C → C}
    (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec fun p : A × B × C => h p.1 p.2.1 p.2.2) :
    Primrec (fun x => (f x).foldr (h x) (g x)) :=
  Primrec.list_foldr (h := fun x p => h x p.1 p.2) hf hg (.mk hh)
@[fun_prop] theorem padd {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg
@[fun_prop] theorem psub {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x - g x) :=
  Primrec.nat_sub.comp hf hg
@[fun_prop] theorem pmul {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg
@[fun_prop] theorem pdiv {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x / g x) :=
  Primrec.nat_div.comp hf hg
@[fun_prop] theorem pmod {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x % g x) :=
  Primrec.nat_mod.comp hf hg
@[fun_prop] theorem ppow {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x ^ g x) :=
  (Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)).comp hf hg
@[fun_prop] theorem ppair {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => Nat.pair (f x) (g x)) :=
  Primrec₂.natPair.comp hf hg

attribute [fun_prop] Primrec.unpair Primrec.option_some
@[fun_prop] theorem pget {f : A → Option B} {g : A → B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x).getD (g x)) := Primrec.option_getD.comp hf hg
@[fun_prop] theorem pindex {f : A → List B} {g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x)[g x]?) := Primrec.list_getElem?.comp hf hg
@[fun_prop] theorem plget {f : A → List B} {g : A → ℕ} (b : B) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x).getD (g x) b) := (Primrec.list_getD b).comp hf hg
@[fun_prop] theorem pnot {f : A → Bool} (hf : Primrec f) :
    Primrec (fun x => !(f x)) := (Primrec.dom_bool Bool.not).comp hf

@[fun_prop] def Check (p : A → Prop) := Primrec (fun a => @decide (p a) (Classical.propDecidable _))
theorem check_iff {p : A → Prop} [DecidablePred p] : Check p ↔ PrimrecPred p := by
  unfold Check PrimrecPred
  have heq : (fun a => @decide (p a) (Classical.propDecidable _)) =
      (fun a => decide (p a)) := by funext; simp
  rw [heq]
@[fun_prop] theorem Check.comp {p : B → Prop} {f : A → B} (hp : Check p) (hf : Primrec f) :
    Check (fun x => p (f x)) := Primrec.comp hp hf
@[fun_prop] theorem Check.const (p : Prop) : Check (fun _ : A => p) := Primrec.const _
@[fun_prop] theorem Check.eq {f g : A → B} (hf : Primrec f) (hg : Primrec g) :
    Check (fun x => f x = g x) := check_iff.mpr (Primrec.eq.comp hf hg)
@[fun_prop] theorem Check.le {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Check (fun x => f x ≤ g x) := check_iff.mpr (Primrec.nat_le.comp hf hg)
@[fun_prop] theorem Check.lt {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Check (fun x => f x < g x) := check_iff.mpr (Primrec.nat_lt.comp hf hg)
@[fun_prop] theorem Check.conj {p q : A → Prop} (hp : Check p) (hq : Check q) :
    Check (fun x => p x ∧ q x) :=
  check_iff.mpr ((check_iff.mp hp).and (check_iff.mp hq))
@[fun_prop] theorem Check.disj {p q : A → Prop} (hp : Check p) (hq : Check q) :
    Check (fun x => p x ∨ q x) :=
  check_iff.mpr ((check_iff.mp hp).or (check_iff.mp hq))
@[fun_prop] theorem Check.neg {p : A → Prop} (hp : Check p) :
    Check (fun x => ¬ p x) := check_iff.mpr ((check_iff.mp hp).not)
@[fun_prop] theorem pite {p : A → Prop} [DecidablePred p] {f g : A → B}
    (hp : Check p) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => if p x then f x else g x) := Primrec.ite (check_iff.mp hp) hf hg
@[fun_prop] theorem pdecide {p : A → Prop} [DecidablePred p] (hp : Check p) :
    Primrec (fun x => decide (p x)) := check_iff.mp hp

def flag (p : Prop) := @decide p (Classical.propDecidable p)
@[simp] theorem flag_true (p : Prop) : flag p = true ↔ p := by simp [flag]
@[simp] theorem flag_false (p : Prop) : flag p = false ↔ ¬p := by simp [flag]
@[fun_prop] theorem pflag {p : A → Prop} (hp : Check p) :
    Primrec (fun x => flag (p x)) := hp

def select (p : Prop) (a b : A) := if p then a else b
@[simp] theorem select_pos {p : Prop} (h : p) (a b : A) : select p a b = a := if_pos h
@[simp] theorem select_neg {p : Prop} (h : ¬p) (a b : A) : select p a b = b := if_neg h
@[fun_prop] theorem pselect {p : A → Prop} {f g : A → B}
    (hp : Check p) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => select (p x) (f x) (g x)) := pite hp hf hg
@[fun_prop] theorem pcond {p : A → Bool} {f g : A → B}
    (hp : Primrec p) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => cond (p x) (f x) (g x)) := Primrec.cond hp hf hg
end Basics
end Effective

end PrimitivePart

section CircuitsPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Finite positive queries to a possibly partial oracle -/
abbrev O := ℕ → Option Bool
abbrev Atom := ℕ × Bool
abbrev Clause := List Atom
abbrev Test := List Clause

def allYes (z : O) (l : Clause) := ∀ a ∈ l, z a.1 = some a.2
def yes (z : O) (u : Test) := ∃ l ∈ u, allYes z l
def truth : Test := [[]]
def lit (a : Atom) : Test := [[a]]
def both (u v : Test) : Test := u.flatMap fun s => v.map fun t => s ++ t
def every (l : List Test) : Test := l.foldr both truth
def substitute (u : Test) (f : Atom → Test) : Test :=
  u.flatMap fun l => every (l.map f)
def negative (u : Test) : Test :=
  every (u.map fun l => l.flatMap fun a => lit (a.1,!a.2))

@[fun_prop] theorem lit_pr : Primrec lit := by unfold lit; fun_prop
@[fun_prop] theorem both_pr {A : Type} [Primcodable A] {u v : A → Test}
    (hu : Primrec u) (hv : Primrec v) : Primrec fun a => both (u a) (v a) := by
  unfold both; fun_prop
@[fun_prop] theorem every_pr : Primrec every := by
  unfold every
  exact pfold (f := id) (h := fun _ => both) Primrec.id (Primrec.const _) (by fun_prop)
@[fun_prop] theorem substitute_pr {A : Type} [Primcodable A] {u : A → Test} {f : A → Atom → Test}
    (hu : Primrec u) (hf : Primrec fun p : A × Atom => f p.1 p.2) :
    Primrec fun a => substitute (u a) (f a) := by
  unfold substitute
  have h : Primrec₂ f := .mk hf
  refine pflat hu ?_
  apply every_pr.comp
  apply pmap
  · exact Primrec.snd
  · exact h.comp (by fun_prop) (by fun_prop)
@[fun_prop] theorem negative_pr : Primrec negative := by unfold negative; fun_prop

variable {z : O} {u v : Test}
@[simp] theorem yes_true (z : O) : yes z truth := by simp [yes,truth,allYes]
@[simp] theorem yes_false (z : O) : ¬ yes z [] := by simp [yes]
@[simp] theorem yes_lit {a : Atom} : yes z (lit a) ↔ z a.1 = some a.2 := by
  rcases a with ⟨j,b⟩; cases b <;> simp [yes,lit,allYes]

@[simp] theorem yes_append : yes z (u ++ v) ↔ yes z u ∨ yes z v := by
  simp [yes,or_and_right, exists_or]

@[simp] theorem yes_flat {A : Type} {l : List A} {f : A → Test} :
    yes z (l.flatMap f) ↔ ∃ a ∈ l, yes z (f a) := by
  simp only [yes,List.mem_flatMap]
  constructor
  · rintro ⟨r,⟨a,ha,h⟩,hr⟩; exact ⟨a,ha,r,h,hr⟩
  · rintro ⟨a,ha,r,h,hr⟩; exact ⟨r,⟨a,ha,h⟩,hr⟩

@[simp] theorem yes_both : yes z (both u v) ↔ yes z u ∧ yes z v := by
  unfold both
  rw [yes_flat]
  simp only [yes,List.mem_map]
  constructor
  · rintro ⟨r,hr,_,⟨t,ht,rfl⟩,h⟩
    exact ⟨⟨r,hr,fun a ha => h a (List.mem_append_left _ ha)⟩,
      ⟨t,ht,fun a ha => h a (List.mem_append_right _ ha)⟩⟩
  · rintro ⟨⟨r,hr,h⟩,⟨t,ht,h'⟩⟩
    exact ⟨r,hr,r++t,⟨t,ht,rfl⟩,fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)⟩

@[simp] theorem yes_every {l : List Test} : yes z (every l) ↔ ∀ v ∈ l, yes z v := by
  induction l with
  | nil => simp [every]
  | cons a l ih =>
    change yes z (both a (every l)) ↔ _
    simp [ih]

@[simp] theorem yes_sub {f : Atom → Test} : yes z (substitute u f) ↔
    ∃ r ∈ u, ∀ a ∈ r, yes z (f a) := by
  simp only [substitute,yes_flat,yes_every,List.forall_mem_map]

theorem yes_negative : yes z (negative u) ↔
    ∀ r ∈ u, ∃ a ∈ r, z a.1 = some (!a.2) := by simp [negative]

theorem conflict (h : yes z (negative u)) (h' : yes z u) : False := by
  obtain ⟨r,hr,h'⟩ := h'
  obtain ⟨a,ha,he⟩ := yes_negative.mp h r hr
  have := Option.some.inj ((h' a ha).symm.trans he)
  cases h : a.2 <;> simp [h] at this

def given (x : ℕ → Bool) : O := fun n => some (x n)
@[simp] theorem total_negative {x : ℕ → Bool} : yes (given x) (negative u) ↔ ¬yes (given x) u := by
  refine ⟨conflict,?_⟩
  intro hn
  simp only [yes,allYes] at hn
  push_neg at hn
  apply yes_negative.mpr
  intro r hr
  obtain ⟨a,ha,h⟩ := hn r hr
  refine ⟨a,ha,?_⟩
  unfold given at *
  cases hx : x a.1 <;> cases hb : a.2 <;> simp_all
end Effective

end CircuitsPart

section PositivePart
namespace Effective
open Nat.Partrec Encodable

/-! ## Effective opens and a universal enumeration -/
variable {A B : Type} [Primcodable A] [Primcodable B]

def Positive (R : A → O → Prop) : Prop :=
  ∃ f : A × ℕ → Test, Primrec f ∧ ∀ a z, R a z ↔ ∃ s, yes z (f (a,s))

theorem Positive.iff {p q : A → O → Prop} (hp : Positive p)
    (h : ∀ a z, p a z ↔ q a z) : Positive q := by
  rw [show q = p from funext fun a => funext fun z => propext (h a z).symm]
  exact hp

theorem Positive.pre {p : A → O → Prop} {f : B → A}
    (hp : Positive p) (hf : Primrec f) : Positive fun b z => p (f b) z := by
  obtain ⟨u,hu,h⟩ := hp
  exact ⟨fun a => u (f a.1, a.2),by fun_prop,fun b z => h _ z⟩

theorem pos_test {u : A → Test} (hu : Primrec u) : Positive fun a z => yes z (u a) :=
  ⟨fun p => u p.1, by fun_prop, fun a z => by simp⟩

theorem pos_check {p : A → Prop} (hp : Check p) : Positive fun a _ => p a := by
  have h := pos_test (u := fun a => select (p a) truth []) (by fun_prop)
  exact h.iff fun a z => by by_cases ha : p a <;> simp [ha]

theorem Positive.and {p q : A → O → Prop} (hp : Positive p) (hq : Positive q) :
    Positive fun a z => p a z ∧ q a z := by
  obtain ⟨u,hu,h⟩ := hp
  obtain ⟨v,hv,h'⟩ := hq
  refine ⟨fun a => both (u (a.1,(Nat.unpair a.2).1)) (v (a.1,(Nat.unpair a.2).2)),
    by fun_prop,?_⟩
  intro a z
  simp only [h,h']
  constructor
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    exact ⟨Nat.pair s t, by simpa using And.intro hs ht⟩
  · rintro ⟨r,hr⟩
    exact ⟨⟨_,(yes_both.mp hr).1⟩,⟨_,(yes_both.mp hr).2⟩⟩

theorem Positive.or {p q : A → O → Prop} (hp : Positive p) (hq : Positive q) :
    Positive fun a z => p a z ∨ q a z := by
  obtain ⟨u,hu,h⟩ := hp
  obtain ⟨v,hv,h'⟩ := hq
  refine ⟨fun a => u a ++ v a, by fun_prop,?_⟩
  intro a z
  simp only [h,h',yes_append,exists_or]

def parse (A : Type) [Primcodable A] [Inhabited A] (n : ℕ) :=
  (decode (α := A) n).getD default
@[fun_prop] theorem parse_pr (A : Type) [Primcodable A] [Inhabited A] :
    Primrec (parse A) := by unfold parse; fun_prop
@[simp] theorem parse_enc [Inhabited A] (a : A) : parse A (encode a) = a := by simp [parse]

theorem Positive.ex [Inhabited B] {p : A × B → O → Prop} (hp : Positive p) :
    Positive fun a z => ∃ b, p (a,b) z := by
  obtain ⟨u,hu,h⟩ := hp
  refine ⟨fun a => u ((a.1,parse B (Nat.unpair a.2).1),(Nat.unpair a.2).2),by fun_prop,?_⟩
  intro a z
  simp only [h]
  constructor
  · rintro ⟨b,s,hs⟩
    exact ⟨Nat.pair (encode b) s,by simpa using hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨_,_,hs⟩

def readTest (c : Code) (n t : ℕ) : Test :=
  ((Code.evaln t c n).bind (decode (α := Test))).getD []

@[fun_prop] theorem readTest_pr {f : A → Code} {g h : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => readTest (f a) (g a) (h a)) := by
  exact Primrec.option_getD.comp
    ((Primrec.option_bind₁ Primrec.decode).comp
      (Code.primrec_evaln.comp ((hh.pair hf).pair hg))) (Primrec.const _)

def accepts (c : Code) (a : A) (z : O) : Prop :=
  ∃ s t, yes z (readTest c (Nat.pair (encode a) s) t)

theorem accept_pos {f : B → Code} {g : B → A} (hf : Primrec f) (hg : Primrec g) :
    Positive (fun a => accepts (f a) (g a)) := by
  refine ⟨fun p => readTest (f p.1) (Nat.pair (encode (g p.1)) (Nat.unpair p.2).1)
    (Nat.unpair p.2).2,by fun_prop,?_⟩
  intro a z
  constructor
  · rintro ⟨s,t,h⟩
    exact ⟨Nat.pair s t,by simpa using h⟩
  · rintro ⟨s,h⟩
    exact ⟨_,_,h⟩

@[fun_prop] theorem curry_pr {f : A → Code} {g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x).curry (g x)) := Code.primrec₂_curry.comp hf hg

theorem readTest_exact {c : Code} {n : ℕ} {u : Test}
    (h : c.eval n = Part.some (encode u)) (z : O) :
    (∃ t, yes z (readTest c n t)) ↔ yes z u := by
  constructor
  · rintro ⟨t,ht⟩
    unfold readTest at ht
    cases he : Code.evaln t c n with
    | none => simp [he] at ht
    | some k =>
      have he' : k ∈ c.eval n := Code.evaln_sound he
      rw [h,Part.mem_some_iff] at he'
      simpa [he,he'] using ht
  · intro hu
    have hk : encode u ∈ c.eval n := by rw [h]; exact Part.mem_some _
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp hk
    exact ⟨t, by simpa [readTest,Option.mem_def.mp ht] using hu⟩

theorem Positive.compile [Inhabited A] [Inhabited B] {p : A × B → O → Prop}
    (hp : Positive p) : ∃ f : A → Code, Primrec f ∧
      ∀ a b z, accepts (f a) b z ↔ p (a,b) z := by
  obtain ⟨u,hu,h⟩ := hp
  let g := fun n => encode (u ((parse A (Nat.unpair n).1,parse B (Nat.unpair (Nat.unpair n).2).1),
    (Nat.unpair (Nat.unpair n).2).2))
  have hg : Primrec g := by unfold g; fun_prop
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hg))
  refine ⟨fun a => c.curry (encode a),by fun_prop,?_⟩
  intro a b z
  rw [h]
  apply exists_congr
  intro s
  apply readTest_exact
  rw [Code.eval_curry,hc]
  change Part.some (g _) = _
  simp [g]

end Effective

end PositivePart

section EClosurePart
namespace Effective
open Nat.Partrec Encodable

/-! ## Finite conjunction, substitution and deterministic answers -/
variable {A B : Type} [Primcodable A] [Primcodable B]

def through (u : A × ℕ → Test) (a : A) (s : ℕ) : Test :=
  (List.range (s+1)).flatMap fun n => u (a,n)

@[fun_prop] theorem through_pr {u : A × ℕ → Test} {a : B → A} {s : B → ℕ}
    (hu : Primrec u) (ha : Primrec a) (hs : Primrec s) :
    Primrec fun y => through u (a y) (s y) := by unfold through; fun_prop

theorem yes_through {z : O} {u : A × ℕ → Test} {a : A} {s : ℕ} :
    yes z (through u a s) ↔ ∃ n ≤ s, yes z (u (a,n)) := by
  simp only [through,yes_flat,List.mem_range,Nat.lt_succ_iff]

theorem bound_list {B : Type} {l : List B} {R : B → ℕ → Prop}
    (h : ∀ a ∈ l, ∃ n, R a n) :
    ∃ s, ∀ a ∈ l, ∃ n ≤ s, R a n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,hn⟩ := h a (List.mem_cons_self ..)
    obtain ⟨s,hs⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max n s,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · exact ⟨n,le_max_left _ _,hn⟩
    · obtain ⟨j,hj,hjb⟩ := hs b h'
      exact ⟨j,hj.trans (le_max_right _ _),hjb⟩

theorem Positive.allList {p : A × B → O → Prop} {l : A → List B}
    (hl : Primrec l) (hp : Positive p) :
    Positive fun a z => ∀ b ∈ l a, p (a,b) z := by
  obtain ⟨u,hu,h⟩ := hp
  refine ⟨fun q => every ((l q.1).map fun b => through u (q.1,b) q.2),by fun_prop,?_⟩
  intro a z
  simp only [yes_every, List.forall_mem_map, yes_through,h]
  exact ⟨fun hh => bound_list hh, fun ⟨_,h'⟩ b hb => by
    obtain ⟨n,_,hn⟩ := h' b hb
    exact ⟨n,hn⟩⟩

theorem Positive.anyList {p : A × B → O → Prop} {l : A → List B}
    (hl : Primrec l) (hp : Positive p) :
    Positive fun a z => ∃ b ∈ l a, p (a,b) z := by
  obtain ⟨u,hu,h⟩ := hp
  refine ⟨fun q => (l q.1).flatMap fun b => u ((q.1,b),q.2),by fun_prop,?_⟩
  intro a z
  simp only [yes_flat,h]
  exact ⟨fun ⟨b,hb,s,hs⟩ => ⟨s,b,hb,hs⟩,fun ⟨s,b,hb,hs⟩ => ⟨b,hb,s,hs⟩⟩

theorem Positive.subst {p : A → O → Prop} {F : A → O → O}
    (hp : Positive p)
    (hf : Positive fun b : A × Atom => fun z => F b.1 z b.2.1 = some b.2.2) :
    Positive fun a z => p a (F a z) := by
  obtain ⟨v,hv,h⟩ := hp
  obtain ⟨u,hu,h'⟩ := hf
  refine ⟨fun q => substitute (v (q.1,(Nat.unpair q.2).1))
    (fun j => through u (q.1,j) (Nat.unpair q.2).2),by fun_prop,?_⟩
  intro a z
  simp only [h,yes_sub,yes_through]
  constructor
  · rintro ⟨s,l,hl,hs⟩
    obtain ⟨t,ht⟩ := bound_list (l := l) (fun b hb => (h' (a,b) z).mp (hs b hb))
    exact ⟨Nat.pair s t,by simp only [Nat.unpair_pair]; exact ⟨l,hl,ht⟩⟩
  · rintro ⟨s,l,hl,hs⟩
    refine ⟨_,l,hl,fun b hb => (h' (a,b) z).mpr ?_⟩
    obtain ⟨n,_,hn⟩ := hs b hb
    exact ⟨n,hn⟩

theorem Positive.uniform {p : A → O → Prop} [Inhabited A] (hp : Positive p) :
    ∃ c : Code, ∀ a z, accepts c a z ↔ p a z := by
  obtain ⟨f,_,hf⟩ := (hp.pre (show Primrec (@Prod.snd Unit A) from Primrec.snd)).compile
  exact ⟨f (),hf ()⟩

/-- A reduction may describe a partial stream on a partial oracle. -/
def effective (F : O → O) := Positive fun b : Atom => fun z => F z b.1 = some b.2

def reducible (y x : ℕ → Bool) :=
  ∃ F : O → O, effective F ∧ F (given x) = given y

theorem effective_id : effective id :=
  (pos_test lit_pr).iff fun _ _ => yes_lit

theorem effective_comp {F G : O → O} (hf : effective F) (hg : effective G) :
    effective (G ∘ F) :=
  Positive.subst (F := fun _ => F) hg (Positive.pre hf Primrec.snd)

theorem reducible.refl (x : ℕ → Bool) : reducible x x := ⟨id,effective_id,rfl⟩

theorem reducible.trans {x y z} (h : reducible y x) (k : reducible z y) : reducible z x := by
  obtain ⟨F,hf,hx⟩ := h
  obtain ⟨G,hg,hy⟩ := k
  exact ⟨G ∘ F,effective_comp hf hg,by rw [Function.comp_apply,hx,hy]⟩

end Effective

end EClosurePart

section RegulatorPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Selecting a unique answer even on bad oracles -/
def sign (n : ℕ) := flag (n % 2 = 1)
@[fun_prop] theorem sign_pr : Primrec sign := by unfold sign; fun_prop

def ask (u : Atom × ℕ → Test) (j n : ℕ) := u ((j,sign n),n/2)

variable (u : Atom × ℕ → Test)
def win (j n : ℕ) : Test :=
  both (ask u j n) (every ((List.range n).map fun i => negative (ask u j i)))

theorem win_iff {j n : ℕ} {z : O} : yes z (win u j n) ↔
    yes z (ask u j n) ∧ ∀ i < n, yes z (negative (ask u j i)) := by
  simp only [win,yes_both,yes_every,List.forall_mem_map,List.mem_range]

theorem win_unique {j n m : ℕ} {z : O} (hn : yes z (win u j n)) (hm : yes z (win u j m)) :
    n = m := by
  rw [win_iff] at hn hm
  exact le_antisymm (le_of_not_gt fun h => conflict (hn.2 m h) hm.1)
    (le_of_not_gt fun h => conflict (hm.2 n h) hn.1)

def arb (z : O) (j : ℕ) : Option Bool :=
  if h : ∃ n, yes z (win u j n) then some (sign h.choose) else none

theorem arb_iff {j : ℕ} {b : Bool} {z : O} :
    arb u z j = some b ↔ ∃ n, yes z (win u j n) ∧ sign n = b := by
  unfold arb
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨h.choose,h.choose_spec,e⟩,
      fun ⟨n,hn,he⟩ => (congrArg sign (win_unique u h.choose_spec hn)).trans he⟩
  next h =>
    simp [show ∀ n, ¬ yes z (win u j n) from not_exists.mp h]

theorem arb_effective (hu : Primrec u) : effective (arb u) := by
  let f := fun a : Atom × ℕ => win u a.1.1 a.2
  have h : Primrec f := by unfold f win ask; fun_prop
  have g : Check (fun a : Atom × ℕ => sign a.2 = a.1.2) := by fun_prop
  exact ((pos_test h).and (pos_check g)).ex.iff fun a z => (arb_iff u (j := a.1) (b := a.2) (z := z)).symm

theorem arb_total {x y : ℕ → Bool} (h : ∀ j b, (∃ t, yes (given x) (u ((j,b),t))) ↔ y j = b) :
    arb u (given x) = given y := by
  funext j
  obtain ⟨t,ht⟩ := (h j (y j)).mpr rfl
  have has : ∃ n, yes (given x) (ask u j n) := by
    cases he : y j with
    | false =>
      refine ⟨2*t,?_⟩
      have hh : sign (2*t) = false := by rw [sign,flag_false]; omega
      rw [ask,hh,show 2*t/2 = t by omega,← he]
      exact ht
    | true =>
      refine ⟨2*t+1,?_⟩
      have hh : sign (2*t+1) = true := by rw [sign,flag_true]; omega
      rw [ask,hh,show (2*t+1)/2 = t by omega,← he]
      exact ht
  exact (arb_iff u).mpr ⟨Nat.find has,(win_iff u).mpr ⟨Nat.find_spec has,
    fun i hi => total_negative.mpr (Nat.find_min has hi)⟩,
    ((h j _).mp ⟨_,Nat.find_spec has⟩).symm⟩

theorem reduction_of_search {p : Atom → O → Prop} (hp : Positive p)
    {x y : ℕ → Bool} (h : ∀ j b, p (j,b) (given x) ↔ y j = b) : reducible y x := by
  obtain ⟨u,hu,hr⟩ := hp
  exact ⟨arb u,arb_effective u hu,arb_total u (fun j b => (hr _ _).symm.trans (h j b))⟩
end Effective

end RegulatorPart

section CompilerPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Uniform composition on indices -/

variable {A : Type} [Primcodable A]

theorem Positive.overList {I : Type} (l : List I)
    {p : I → A → O → Prop} (hp : ∀ i, Positive (p i)) :
    Positive fun a z => ∀ i ∈ l, p i a z := by
  induction l with
  | nil => exact (pos_check (Check.const True)).iff fun a z => by simp
  | cons i l ih => exact ((hp i).and ih).iff fun a z => by simp

theorem Positive.oneList {I : Type} (l : List I)
    {p : I → A → O → Prop} (hp : ∀ i, Positive (p i)) :
    Positive fun a z => ∃ i ∈ l, p i a z := by
  induction l with
  | nil => exact (pos_check (Check.const False)).iff fun a z => by simp
  | cons i l ih => exact ((hp i).or ih).iff fun a z => by simp

theorem Positive.threshold {I : Type} [Fintype I]
    (n : ℕ) {p : I → A → O → Prop} (hp : ∀ i, Positive (p i)) :
    Positive (fun a z => n < (Finset.univ.filter fun i => p i a z).card) := by
  let l := (Finset.univ : Finset I).powerset.toList
  have h := fun s : Finset I =>
    (pos_check (Check.const (n < s.card))).and (Positive.overList s.toList hp)
  apply (Positive.oneList l h).iff
  intro a z
  simp only [l,Finset.mem_toList,Finset.mem_powerset,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨s,hs,hs'⟩
    exact hs.trans_le (Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,hs' i hi⟩))
  · exact fun hn => ⟨_,hn,fun i hi => (Finset.mem_filter.mp hi).2⟩

def represents (c : Code) (F : O → O) := ∀ a : Atom, ∀ z,
  accepts c a z ↔ F z a.1 = some a.2

theorem effective.has_code {F : O → O} (hf : effective F) : ∃ c, represents c F :=
  Positive.uniform hf

theorem Positive.substituteAt {p : A → O → Prop} {q : A × Atom → O → Prop}
    (hp : Positive p) (hq : Positive q) :
    ∃ r : A → O → Prop, Positive r ∧ ∀ a z y, (∀ b, q (a,b) z ↔ y b.1 = some b.2) →
      (r a z ↔ p a y) := by
  obtain ⟨u,hu,h⟩ := hp
  let R := fun (k : (A × ℕ) × Clause) (z : O) => ∀ b ∈ k.2, q (k.1.1,b) z
  have hr : Positive R :=
    Positive.allList Primrec.snd (hq.pre (f := fun k : ((A × ℕ) × Clause) × Atom =>
      (k.1.1.1,k.2)) (by fun_prop))
  refine ⟨_,(Positive.anyList hu hr).ex,?_⟩
  intro a z y hy
  simp only [R,h,yes,allYes,hy]

theorem compile_branch {Q R : O → O} (hq : effective Q) (hr : effective R) :
    ∃ r : Code × Atom → O → Prop, Positive r ∧
      ∀ c F, represents c F → ∀ a : Atom, ∀ z,
        r (c,a) z ↔ R (F (Q z)) a.1 = some a.2 := by
  have hp : Positive fun b : Code × Atom => fun z => accepts b.1 b.2 (Q z) :=
    Positive.subst (F := fun _ => Q) (accept_pos Primrec.fst Primrec.snd)
      (Positive.pre hq Primrec.snd)
  obtain ⟨r,h,h'⟩ := Positive.substituteAt
    (Positive.pre hr (show Primrec (@Prod.snd Code Atom) from Primrec.snd))
    (hp.pre (f := fun k : (Code × Atom) × Atom => (k.1.1,k.2)) (by fun_prop))
  exact ⟨r,h,fun c F hc a z => h' (c,a) z (F (Q z)) (fun b => hc b (Q z))⟩

/-- An enumeration sufficient for pointwise reductions. -/
def raw (c : Code) (p : Atom × ℕ) :=
  readTest c (Nat.pair (encode p.1) (Nat.unpair p.2).1) (Nat.unpair p.2).2
def machines (i : ℕ) := arb (raw (parse Code i))
theorem machines_eff (i : ℕ) : effective (machines i) := by
  apply arb_effective
  unfold raw
  fun_prop

theorem machines_exist {x y : ℕ → Bool} (h : reducible y x) :
    ∃ i, machines i (given x) = given y := by
  obtain ⟨F,hF,hx⟩ := h
  obtain ⟨c,hc⟩ := effective.has_code hF
  refine ⟨encode c,?_⟩
  rw [machines,parse_enc]
  apply arb_total
  intro j b
  have h0 : accepts c (j,b) (given x) ↔ y j = b := by
    rw [hc,hx]
    simp [given]
  apply Iff.trans _ h0
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨_,_,hs⟩
  · rintro ⟨s,t,hs⟩
    exact ⟨Nat.pair s t,by simpa [raw] using hs⟩

end Effective

end CompilerPart

namespace Effective
open Nat.Partrec Encodable

@[fun_prop] theorem preplicate {A B : Type} [Primcodable A] [Primcodable B]
    {n : A → ℕ} {b : A → B} (hn : Primrec n) (hb : Primrec b) :
    Primrec (fun x => List.replicate (n x) (b x)) := by
  have h : Primrec (fun x => (List.range (n x)).map (fun _ => b x)) := by fun_prop
  exact h.of_eq (fun x => by simp)

def join (x y : Tape) : Tape := fun j =>
  if j%2 = 0 then x (j/2) else y (j/2)

@[simp] theorem join_even (x y : Tape) (i : ℕ) : join x y (2*i) = x i := by
  rw [join,if_pos (by omega),show 2*i/2 = i by omega]
@[simp] theorem join_odd (x y : Tape) (i : ℕ) : join x y (2*i+1) = y i := by
  rw [join,if_neg (by omega),show (2*i+1)/2 = i by omega]

theorem join_split (x : Tape) : join (fun i => x (2*i)) (fun i => x (2*i+1)) = x := by
  funext i
  unfold join
  split
  · exact congrArg x (show 2*(i/2) = i by omega)
  · exact congrArg x (show 2*(i/2)+1 = i by omega)

def event (u : Test) := {x : Tape | yes (given x) u}
theorem event_clopen (u : Test) : IsClopen (event u) := by
  let E := fun r : Clause => ⋂ a ∈ r.toFinset, {x : Tape | x a.1 = a.2}
  have he : event u = ⋃ r ∈ u.toFinset, E r := by
    ext x
    simp only [event,yes,allYes,given,E,Set.mem_setOf_eq,Set.mem_iUnion,
      Set.mem_iInter,List.mem_toFinset,Option.some.injEq,exists_prop]
  rw [he]
  exact isClopen_biUnion_finset fun r _ => isClopen_biInter_finset fun a _ =>
    (isClopen_discrete {a.2}).preimage (f := fun x : Tape => x a.1) (continuous_apply _)

theorem positive_open {p : Atom → O → Prop} (h : Positive p) (a : Atom) :
    IsOpen {z : Tape | p a (given z)} := by
  obtain ⟨u,_,hu⟩ := h
  have he : {z : Tape | p a (given z)} = ⋃ s, event (u (a,s)) := by
    ext z; simp only [hu,Set.mem_setOf_eq,Set.mem_iUnion,event]
  rw [he]
  exact isOpen_iUnion fun s => (event_clopen _).isOpen

section
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem Check.iff {p q : A → Prop} (hp : Check p) (he : ∀ a, p a ↔ q a) : Check q := by
  rw [show q = p from funext fun a => propext (he a).symm]; exact hp

def allFlags (l : List Bool) := l.foldr Bool.and true
@[fun_prop] theorem allFlags_pr : Primrec allFlags :=
  pfold (f := id) (h := fun _ => Bool.and) Primrec.id (Primrec.const _)
    ((Primrec.dom_bool₂ Bool.and).comp (by fun_prop) (by fun_prop))

theorem flags_all (l : List Bool) : allFlags l = true ↔ ∀ b ∈ l, b = true := by
  induction l with
  | nil => simp [allFlags]
  | cons b l ih =>
    change (b && allFlags l) = true ↔ _
    simp [ih]

theorem Check.allList {f : A → List B} {p : A → B → Prop}
    (hf : Primrec f) (hp : Check (fun k : A × B => p k.1 k.2)) :
    Check (fun a => ∀ b ∈ f a, p a b) := by
  have h := pmap (g := fun a b => flag (p a b)) hf (pflag hp)
  apply (Check.eq (allFlags_pr.comp h) (Primrec.const true)).iff
  intro a
  simp only [flags_all,List.forall_mem_map,flag_true]

theorem Check.anyList {f : A → List B} {p : A → B → Prop}
    (hf : Primrec f) (hp : Check (fun k : A × B => p k.1 k.2)) :
    Check (fun a => ∃ b ∈ f a, p a b) := by
  apply (Check.allList (p := fun a b => ¬ p a b) hf hp.neg).neg.iff
  intro a; simp
end

def incompatible (u : Test) : Prop := ∀ r ∈ u,
    ∃ a ∈ r, ∃ b ∈ r, a.1 = b.1 ∧ a.2 = !b.2

theorem incompatible_pr : Check incompatible := by
  unfold incompatible
  exact Check.allList (f := @id Test)
    (p := fun (_ : Test) (r : Clause) => ∃ a ∈ r, ∃ b ∈ r, a.1 = b.1 ∧ a.2 = !b.2) Primrec.id
    (Check.anyList (f := @Prod.snd Test Clause)
      (p := fun (t : Test × Clause) (a : Atom) => ∃ b ∈ t.2, a.1 = b.1 ∧ a.2 = !b.2)
      Primrec.snd (Check.anyList (f := fun q : (Test × Clause) × Atom => q.1.2)
        (p := fun (q : (Test × Clause) × Atom) (b : Atom) => q.2.1 = b.1 ∧ q.2.2 = !b.2) (by fun_prop) (by fun_prop)))

theorem incompatible_iff (u : Test) : incompatible u ↔ ∀ x, ¬ yes (given x) u := by
  constructor
  · rintro h x ⟨r,hr,ht⟩
    obtain ⟨⟨i,a⟩,ha,⟨j,b⟩,hb,hij,hab⟩ := h r hr
    have h1 : x i = a := Option.some.inj (ht _ ha)
    have h2 : x j = b := Option.some.inj (ht _ hb)
    change i = j at hij
    change a = (!b) at hab
    subst j
    cases b <;> simp_all
  · intro h r hr
    by_contra! hn
    let x : Tape := fun i => flag ((i,true) ∈ r)
    apply h x
    refine ⟨r,hr,?_⟩
    rintro ⟨i,b⟩ hb
    change some (flag ((i,true) ∈ r)) = some b
    cases b with
    | true => simp [hb]
    | false =>
      rw [Option.some.injEq,flag_false]
      exact fun h' => hn (i,false) hb (i,true) h' rfl rfl

def fill (z : O) : Tape := fun j => (z j).getD false

def readAt (s : Finset ℕ) (f : Tape → ℕ) (z : O) :=
  if ∀ j ∈ s, z j ≠ none then some (f (fill z)) else none

theorem readAt_given (s : Finset ℕ) (f : Tape → ℕ) (z : Tape) :
    readAt s f (given z) = some (f z) := by
  have h : ∀ j ∈ s, given z j ≠ none := by simp [given]
  rw [readAt,if_pos h]
  rfl

def localOn (s : Finset ℕ) (f : Tape → ℕ) :=
  ∀ x y : Tape, (∀ j ∈ s, x j = y j) → f x = f y

def selectMachine (r : O → Option ℕ) (g : ℕ → O → O) : O → O := fun z =>
  match r z with
  | some j => g j z
  | Option.none => fun _ => none

theorem finite_select {s : Finset ℕ} {r : Tape → ℕ} (hr : localOn s r)
    {g : ℕ → O → O} (hg : ∀ j, effective (g j)) :
    effective (selectMachine (readAt s r) g) := by
  let l := (Finset.univ : Finset (s → Bool)).toList
  let y := fun (q : s → Bool) (i : ℕ) => if h : i ∈ s then q ⟨i,h⟩ else false
  have h : ∀ q : s → Bool, Positive (fun a : Atom => fun z =>
      (∀ j ∈ s.toList, z j = some (y q j)) ∧ g (r (y q)) z a.1 = some a.2) := by
    intro q
    apply Positive.and _ (hg _)
    apply Positive.overList
    intro i
    exact (pos_test (Primrec.const (lit (i,y q i)))).iff fun a z => yes_lit
  apply (Positive.oneList l h).iff
  intro a z
  simp only [l,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,hq,hg'⟩
    have hv : ∀ i ∈ s, z i ≠ none := fun i hi => by rw [hq i hi]; simp
    have he : r (fill z) = r (y q) := hr _ _ fun i hi => by rw [fill,hq i hi]; rfl
    simp only [selectMachine,readAt,if_pos hv, he]
    exact hg'
  · intro h'
    by_cases hv : ∀ i ∈ s, z i ≠ none
    · let q := fun i : s => fill z i
      have hy : ∀ i ∈ s, fill z i = y q i := fun i hi => by simp [y,hi,q]
      refine ⟨q,?_,?_⟩
      · intro i hi
        rw [← hy i hi,fill]
        cases he : z i with
        | none => exact (hv i hi he).elim
        | some b => rfl
      · simp only [selectMachine,readAt,if_pos hv,hr _ _ hy] at h'
        exact h'
    · simp [selectMachine,readAt,hv] at h'

def useOf (u : Test) := u.flatten.foldr (fun a (n : ℕ) => a.1+1+n) 0

@[fun_prop] theorem useOf_pr : Primrec useOf := by unfold useOf; fun_prop

theorem lt_use {a : Atom} {r : Clause} {u : Test} (hr : r ∈ u) (ha : a ∈ r) :
    a.1 < useOf u := by
  have hh := List.mem_flatten.mpr (show ∃ l ∈ u, a ∈ l from ⟨r,hr,ha⟩)
  unfold useOf
  generalize u.flatten = l at *
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hh with h|h
    · rw [h]; omega
    · have := ih h; omega

end Effective

section TablesPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Finite tables of values evaluated on a total oracle -/
variable {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]

abbrev Table (B : Type) := List (B × Test)
def realizes (u : Table B) (x : ℕ → Bool) (b : B) :=
  ∃ t, (b,t) ∈ u ∧ yes (given x) t

def Tab (f : A → (ℕ → Bool) → B) : Prop :=
  ∃ t : A → Table B, Primrec t ∧ ∀ a x b, realizes (t a) x b ↔ f a x = b

def pureT (b : B) : Table B := [(b,truth)]
def connect (u : Table B) (g : B → Table C) : Table C :=
  u.flatMap fun p => (g p.1).map fun q => (q.1,both p.2 q.2)
@[fun_prop] theorem pureT_pr : Primrec (@pureT B) := by unfold pureT; fun_prop

@[fun_prop] theorem connect_pr {u : A → Table B} {g : A → B → Table C}
    (hu : Primrec u) (hg : Primrec fun k : A × B => g k.1 k.2) :
    Primrec (fun a => connect (u a) (g a)) := by
  unfold connect
  apply pflat hu
  apply pmap
  · exact hg.comp (g := fun a : A × B × Test => (a.1,a.2.1)) (by fun_prop)
  · fun_prop

@[simp] theorem realizes_pure (x : ℕ → Bool) (a b : B) : realizes (pureT a) x b ↔ a = b := by
  simp [pureT,realizes,eq_comm]

theorem realizes_connect (u : Table B) (g : B → Table C) (x : ℕ → Bool) (c : C) :
    realizes (connect u g) x c ↔ ∃ b, realizes u x b ∧ realizes (g b) x c := by
  constructor
  · rintro ⟨t,ht,hy⟩
    obtain ⟨⟨b,w⟩,hw,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨c',v⟩,hv,he⟩ := List.mem_map.mp h
    change (c', both w v) = (c,t) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [yes_both] at hy
    exact ⟨b,⟨w,hw,hy.1⟩,v,hv,hy.2⟩
  · rintro ⟨b,⟨r,hr,hy⟩,⟨s,hs,hz⟩⟩
    exact ⟨both r s,List.mem_flatMap.mpr ⟨(b,r),hr,List.mem_map.mpr ⟨(c,s),hs,rfl⟩⟩,
      yes_both.mpr ⟨hy,hz⟩⟩

namespace Tab
theorem pure {f : A → B} (h : Primrec f) : Tab fun a _ => f a :=
  ⟨fun a => pureT (f a),by fun_prop, fun _ _ _ => realizes_pure _ _ _⟩

theorem ofEq {f g : A → (ℕ → Bool) → B} (h : Tab f)
    (he : ∀ a x, f a x = g a x) : Tab g := by
  rw [show g = f from (funext fun a => funext (he a)).symm]; exact h

theorem pre {g : B → (ℕ → Bool) → C} {f : A → B} (hg : Tab g) (hf : Primrec f) :
    Tab fun a => g (f a) := by
  obtain ⟨v,hv,h⟩ := hg
  exact ⟨fun a => v (f a),hv.comp hf,fun a => h _⟩

theorem bind {f : A → (ℕ → Bool) → B} {g : A × B → (ℕ → Bool) → C}
    (hf : Tab f) (hg : Tab g) : Tab fun a x => g (a,f a x) x := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  refine ⟨fun a => connect (u a) (fun b => v (a,b)),by fun_prop,?_⟩
  intro a x c
  simp only [realizes_connect,h,h',exists_eq_left']

theorem pair {f : A → (ℕ → Bool) → B} {g : A → (ℕ → Bool) → C}
    (hf : Tab f) (hg : Tab g) : Tab fun a x => (f a x,g a x) := by
  exact hf.bind (g := fun p x => (p.2,g p.1 x))
    ((hg.pre Primrec.fst).bind (g := fun k _ => (k.1.2,k.2)) (pure (by fun_prop)))

theorem map {f : A → (ℕ → Bool) → B} (hf : Tab f)
    {g : B → C} (hg : Primrec g) : Tab fun a x => g (f a x) :=
  hf.bind (g := fun k _ => g k.2) (pure (hg.comp Primrec.snd))

theorem map₂ {f : A → (ℕ → Bool) → B} {g : A → (ℕ → Bool) → C}
    (hf : Tab f) (hg : Tab g) {h : B × C → D} (hh : Primrec h) :
    Tab fun a x => h (f a x,g a x) := (hf.pair hg).map hh

theorem flagTest {t : A → Test} (h : Primrec t) :
    Tab fun a x => flag (yes (given x) (t a)) := by
  refine ⟨fun a => [(true,t a),(false,negative (t a))],by fun_prop,?_⟩
  intro a x b
  cases b <;> simp [realizes]

theorem read {i : A → ℕ} (hi : Primrec i) : Tab (fun a x => x (i a)) := by
  apply (flagTest (t := fun a => lit (i a,true)) (by fun_prop)).ofEq
  intro a x
  cases h : x (i a) <;> simp [given,h]

theorem toTest {f : A → (ℕ → Bool) → Bool} (hf : Tab f) :
    ∃ u : A → Test, Primrec u ∧ ∀ a x, yes (given x) (u a) ↔ f a x = true := by
  obtain ⟨v,hv,h⟩ := hf
  refine ⟨fun a => (v a).flatMap fun p => select (p.1 = true) p.2 [],by fun_prop,?_⟩
  intro a x
  rw [← h a x true,yes_flat]
  have yes_sel : ∀ (p : Prop) (u : Test), yes (given x) (select p u []) ↔ p ∧ yes (given x) u :=
    fun p u => by by_cases h : p <;> simp [h]
  simp only [yes_sel,realizes]
  constructor
  · rintro ⟨⟨b,t⟩,ht,he,h'⟩
    change b = true at he
    exact ⟨t,he ▸ ht,h'⟩
  · rintro ⟨t,ht,h'⟩
    exact ⟨(true,t),ht,rfl,h'⟩

end Tab
end Effective

end TablesPart

section QueriesPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Predicates with a finite test, or a search for positive evidence -/
variable {A B : Type} [Primcodable A] [Primcodable B]
abbrev Tape0 := ℕ → Bool

def Query (p : A → Tape0 → Prop) :=
  ∃ u : A → Test, Primrec u ∧ ∀ a x, yes (given x) (u a) ↔ p a x

def Search (p : A → Tape0 → Prop) :=
  ∃ q : A → O → Prop, Positive q ∧ ∀ a x, q a (given x) ↔ p a x

variable {p q : A → Tape0 → Prop}

theorem Query.iff (hp : Query p) (h : ∀ a x, p a x ↔ q a x) : Query q := by
  rw [show q = p from funext fun a => funext fun x => propext (h a x).symm]; exact hp

theorem Search.iff (hp : Search p) (h : ∀ a x, p a x ↔ q a x) : Search q := by
  rw [show q = p from funext fun a => funext fun x => propext (h a x).symm]; exact hp

theorem Query.pure {r : A → Prop} (hr : Check r) : Query fun a _ => r a :=
  ⟨fun a => select (r a) truth [],by fun_prop,fun a x => by by_cases ha : r a <;> simp [ha]⟩

theorem Query.search (hp : Query p) : Search p := by
  obtain ⟨u,hu,h⟩ := hp
  exact ⟨_,pos_test hu,h⟩

theorem Query.pre {f : B → A} (hp : Query p) (hf : Primrec f) : Query fun b => p (f b) := by
  obtain ⟨u,hu,h⟩ := hp
  exact ⟨_,hu.comp hf,fun b => h _⟩

theorem Search.pre {f : B → A} (hp : Search p) (hf : Primrec f) : Search fun b => p (f b) := by
  obtain ⟨u,hu,h⟩ := hp
  exact ⟨_,hu.pre hf,fun b => h _⟩

theorem Query.and (hp : Query p) (hq : Query q) : Query fun a x => p a x ∧ q a x := by
  obtain ⟨u,hu,h⟩ := hp
  obtain ⟨v,hv,h'⟩ := hq
  exact ⟨fun a => both (u a) (v a),by fun_prop,fun a x => by simp only [yes_both,h,h']⟩

theorem Query.or (hp : Query p) (hq : Query q) : Query fun a x => p a x ∨ q a x := by
  obtain ⟨u,hu,h⟩ := hp
  obtain ⟨v,hv,h'⟩ := hq
  exact ⟨fun a => u a ++ v a,by fun_prop,fun a x => by simp only [yes_append,h,h']⟩

theorem Query.not (hp : Query p) : Query fun a x => ¬p a x := by
  obtain ⟨u,hu,h⟩ := hp
  exact ⟨fun a => negative (u a),by fun_prop,fun a x => by simp only [total_negative,h]⟩

theorem Search.and (hp : Search p) (hq : Search q) : Search fun a x => p a x ∧ q a x := by
  obtain ⟨u,hu,h⟩ := hp
  obtain ⟨v,hv,h'⟩ := hq
  exact ⟨_,hu.and hv,fun a x => by simp only [h,h']⟩

theorem Search.ex [Inhabited B] {r : A × B → Tape0 → Prop} (hr : Search r) :
    Search fun a x => ∃ b, r (a,b) x := by
  obtain ⟨u,hu,h⟩ := hr
  exact ⟨_,hu.ex,fun a x => by simp only [h]⟩

theorem Query.bAll {f : A → ℕ} (hf : Primrec f) {r : A × ℕ → Tape0 → Prop}
    (hr : Query r) : Query fun a x => ∀ i < f a, r (a,i) x := by
  obtain ⟨u,hu,h⟩ := hr
  refine ⟨fun a => every ((List.range (f a)).map fun i => u (a,i)),by fun_prop,?_⟩
  intro a x
  simp only [yes_every,List.forall_mem_map,List.mem_range,h]

theorem Query.bEx {f : A → ℕ} (hf : Primrec f) {r : A × ℕ → Tape0 → Prop}
    (hr : Query r) : Query fun a x => ∃ i < f a, r (a,i) x := by
  obtain ⟨u,hu,h⟩ := hr
  refine ⟨fun a => (List.range (f a)).flatMap fun i => u (a,i),by fun_prop,?_⟩
  intro a x
  simp only [yes_flat,List.mem_range,h]

theorem Query.tab (hp : Query p) : Tab fun a x => flag (p a x) := by
  obtain ⟨u,hu,h⟩ := hp
  exact (Tab.flagTest hu).ofEq (fun a x => by rw [h])

theorem Tab.query {g : A → Tape0 → B} (hg : Tab g) {r : B → Prop} (hr : Check r) :
    Query fun a x => r (g a x) := by
  obtain ⟨u,hu,h⟩ := (hg.map (pflag hr)).toTest
  exact ⟨u,hu,fun a x => (h a x).trans (flag_true _)⟩

theorem Search.reduces {r : Atom → Tape0 → Prop} (hr : Search r)
    {x y : Tape0} (h : ∀ j b, r (j,b) x ↔ y j = b) : reducible y x := by
  obtain ⟨q,hq,h'⟩ := hr
  exact reduction_of_search hq (fun j b => (h' _ x).trans (h j b))

/-- Primitive recursion for a finite sequence of operations, each of which
may inspect the oracle. -/
def foldF {C : Type} (u : A × ℕ → Table B) (f : B → C → C) (b : C)
    (a : A) (l : List ℕ) :=
  l.foldr (fun i t => connect (u (a,i)) (fun y => connect t (fun z => pureT (f y z)))) (pureT b)

theorem foldF_ok {C : Type} [Primcodable C] (u : A × ℕ → Table B) (f : B → C → C) (b : C)
    (a : A) (l : List ℕ) (x : Tape0) (v : ℕ → B)
    (hu : ∀ i y, realizes (u (a,i)) x y ↔ v i = y) (z : C) :
    realizes (foldF u f b a l) x z ↔ l.foldr (fun i w => f (v i) w) b = z := by
  induction l generalizing z with
  | nil => exact realizes_pure _ _ _
  | cons i l ih =>
    change realizes (connect (u (a,i)) (fun y =>
      connect (foldF u f b a l) (fun z => pureT (f y z)))) x z ↔ _
    simp only [realizes_connect,realizes_pure,hu,ih,List.foldr_cons,exists_eq_left']

theorem Tab.fold {C : Type} [Primcodable C] {v : A × ℕ → Tape0 → B}
    (hv : Tab v) {f : B → C → C} (hf : Primrec₂ f) (b : C)
    {g : A → ℕ} (hg : Primrec g) :
    Tab fun a x => (List.range (g a)).foldr (fun i w => f (v (a,i) x) w) b := by
  obtain ⟨u,hu,h⟩ := hv
  have hf' : Primrec (fun t : B × C => f t.1 t.2) := hf
  refine ⟨fun a => foldF u f b a (List.range (g a)),?_,
    fun a x z => foldF_ok _ _ _ _ _ _ _ (fun i y => h _ _ _) _⟩
  unfold foldF
  apply pfold (by fun_prop) (Primrec.const _)
  apply connect_pr (by fun_prop)
  apply connect_pr (by fun_prop)
  exact pureT_pr.comp (hf.comp (by fun_prop) (by fun_prop))
end Effective

end QueriesPart

namespace Effective

def sameDegree (x y : Tape) := reducible x y ∧ reducible y x
def strictlyBelow (x y : Tape) := reducible x y ∧ ¬ reducible y x

variable {x y z : Tape}

theorem sameDegree.refl (x : Tape) : sameDegree x x := ⟨.refl _,.refl _⟩
theorem sameDegree.symm (h : sameDegree x y) : sameDegree y x := ⟨h.2,h.1⟩
theorem sameDegree.trans (h : sameDegree x y) (k : sameDegree y z) :
    sameDegree x z := ⟨k.1.trans h.1,h.2.trans k.2⟩

theorem reducible.reindex (x : Tape) {f : ℕ → ℕ} (hf : Primrec f) :
    reducible (x ∘ f) x := by
  refine ⟨fun u j => u (f j),?_,rfl⟩
  exact (pos_test (u := fun p : Atom => lit (f p.1,p.2)) (by fun_prop)).iff
    (fun a z => yes_lit)

theorem left_join (x y : Tape) : reducible x (join x y) := by
  have he : join x y ∘ (fun j => 2*j) = x := funext fun _ => join_even _ _ _
  simpa only [he] using reducible.reindex (join x y) (f := fun j => 2*j) (by fun_prop)

theorem right_join (x y : Tape) : reducible y (join x y) := by
  have he : join x y ∘ (fun j => 2*j+1) = y := funext fun _ => join_odd _ _ _
  simpa only [he] using reducible.reindex (join x y) (f := fun j => 2*j+1) (by fun_prop)

theorem reducible.merge (hx : reducible x z) (hy : reducible y z) :
    reducible (join x y) z := by
  obtain ⟨F,hF,hx⟩ := hx
  obtain ⟨G,hG,hy⟩ := hy
  let p := fun a : Atom => (a.1/2,a.2)
  have hp : Primrec p := by unfold p; fun_prop
  have ht : Check (fun a : Atom => a.1%2 = 0) := by fun_prop
  apply reduction_of_search (((pos_check ht).and (Positive.pre hF hp)).or
    ((pos_check ht.neg).and (Positive.pre hG hp)))
  intro j b
  rw [hx,hy]
  by_cases h : j%2 = 0 <;> simp [p,join,given,h]

theorem sameDegree.merge {u v : Tape} (h : sameDegree x y) (k : sameDegree u v) :
    sameDegree (join x u) (join y v) :=
  ⟨((left_join _ _).trans h.1).merge ((right_join _ _).trans k.1),
    ((left_join _ _).trans h.2).merge ((right_join _ _).trans k.2)⟩

end Effective

section RelativePart
namespace Effective
open Nat.Partrec Encodable
open scoped Computability
namespace Oracle

/-! ## Comparison with mathlib's oracle recursion

The rules here are the rules of `RecursiveIn`, with the input bit stream
left as a free variable. A derivation is one program, used on every input.
-/
abbrev PF := ℕ →. ℕ
abbrev Family := Tape → PF

def bit (x : Tape) (i : ℕ) := (x i).toNat
def oracle (x : Tape) : PF := fun i => Part.some (bit x i)

def pairing (f g : PF) : PF := fun j => Nat.pair <$> f j <*> g j
def composition (f g : PF) : PF := fun j => g j >>= f
def iter (f g : PF) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | n+1 => (iter f g a n).bind fun v => g (Nat.pair a (Nat.pair n v))
def inductionOp (f g : PF) : PF := fun j =>
  let (a,n) := Nat.unpair j
  n.rec (f a) fun y ih => do
    let i ← ih
    g (Nat.pair a (Nat.pair y i))
def mu (f : PF) : PF :=
  fun a => Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

inductive Program : Family → Prop
  | zero : Program fun _ _ => 0
  | succ : Program fun _ => Nat.succ
  | left : Program fun _ n => (Nat.unpair n).1
  | right : Program fun _ n => (Nat.unpair n).2
  | read : Program oracle
  | pair {f g} : Program f → Program g → Program fun x => pairing (f x) (g x)
  | comp {f g} : Program f → Program g → Program fun x => composition (f x) (g x)
  | prec {f g} : Program f → Program g → Program fun x => inductionOp (f x) (g x)
  | rfind {f} : Program f → Program fun x => mu (f x)

theorem Program.run {p} (hp : Program p) (x : Tape) : p x ≤ᵀ oracle x := by
  induction hp with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | read => exact TuringReducible.refl _
  | pair _ _ ih₁ ih₂ => exact RecursiveIn.pair ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact RecursiveIn.comp ih₁ ih₂
  | prec _ _ ih₁ ih₂ => exact RecursiveIn.prec ih₁ ih₂
  | rfind _ ih => exact RecursiveIn.rfind ih

theorem lift_reduction {x : Tape} {f : PF} (h : f ≤ᵀ oracle x) :
    ∃ p, Program p ∧ p x = f := by
  change RecursiveIn {oracle x} f at h
  generalize he : ({oracle x} : Set PF) = s at h
  induction h with
  | zero => exact ⟨_,.zero,rfl⟩
  | succ => exact ⟨_,.succ,rfl⟩
  | left => exact ⟨_,.left,rfl⟩
  | right => exact ⟨_,.right,rfl⟩
  | oracle g hg =>
    rw [← he,Set.mem_singleton_iff] at hg
    exact ⟨_,.read,hg.symm⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,rfl⟩ := ih₁
    obtain ⟨_,h₂,rfl⟩ := ih₂
    exact ⟨_,.pair h₁ h₂,rfl⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,rfl⟩ := ih₁
    obtain ⟨_,h₂,rfl⟩ := ih₂
    exact ⟨_,.comp h₁ h₂,rfl⟩
  | prec _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,rfl⟩ := ih₁
    obtain ⟨_,h₂,rfl⟩ := ih₂
    exact ⟨_,.prec h₁ h₂,rfl⟩
  | rfind _ ih =>
    obtain ⟨_,h₁,rfl⟩ := ih
    exact ⟨_,.rfind h₁,rfl⟩

theorem partrec_constant {p : PF} (h : Nat.Partrec p) : Program (fun _ => p) := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | prec _ _ ih₁ ih₂ => exact .prec ih₁ ih₂
  | rfind _ ih => exact .rfind ih

theorem pair_mem {f g : PF} {a b : ℕ} :
    b ∈ pairing f g a ↔ (Nat.unpair b).1 ∈ f a ∧ (Nat.unpair b).2 ∈ g a := by
  change b ∈ ((f a).map Nat.pair).bind (fun k => (g a).map k) ↔ _
  simp only [Part.mem_bind_iff,Part.mem_map_iff]
  constructor
  · rintro ⟨k,⟨r,hr,rfl⟩,s,hs,rfl⟩
    simp [hr,hs]
  · rintro ⟨hr,hs⟩
    exact ⟨_,⟨_,hr,rfl⟩,_,hs,Nat.pair_unpair _⟩

theorem mu_mem {f : PF} {a b : ℕ} : b ∈ mu f a ↔
    0 ∈ f (Nat.pair a b) ∧ ∀ n < b, ∃ v, v ∈ f (Nat.pair a n) ∧ v ≠ 0 := by
  simp only [mu,Nat.mem_rfind,Part.map_eq_map,Part.mem_map_iff,decide_eq_true_eq,
    decide_eq_false_iff_not,exists_eq_right]


theorem induction_eq (f g : PF) (a n : ℕ) :
    inductionOp f g (Nat.pair a n) = iter f g a n := by
  induction n with
  | zero => simp [inductionOp,iter]
  | succ n ih =>
    rw [iter,← ih]
    simp [inductionOp]

def validRun (f g : PF) (a n b : ℕ) (r : ℕ → ℕ) :=
  r n = b ∧ r 0 ∈ f a ∧ ∀ k < n, r (k+1) ∈ g (Nat.pair a (Nat.pair k (r k)))

theorem iter_mem {f g : PF} {a n b : ℕ} :
    b ∈ iter f g a n ↔ ∃ r, validRun f g a n b r := by
  induction n generalizing b with
  | zero =>
    rw [iter]
    exact ⟨fun h => ⟨fun _ => b,rfl,h,by simp⟩,by rintro ⟨r,rfl,h,_⟩; exact h⟩
  | succ n ih =>
    rw [iter,Part.mem_bind_iff]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨r,rfl,h₀,h₁⟩ := ih.mp hv
      refine ⟨fun j => if j ≤ n then r j else b, by simp, by simpa using h₀,?_⟩
      intro k hk
      by_cases he : k = n
      · subst k; simpa using h
      · simpa [show k+1 ≤ n by omega,show k ≤ n by omega] using h₁ k (by omega)
    · rintro ⟨r,rfl,h₀,h₁⟩
      exact ⟨r n,ih.mpr ⟨r,rfl,h₀,fun k hk => h₁ k (by omega)⟩,h₁ n (by omega)⟩

theorem induction_mem {f g : PF} {a b : ℕ} :
    b ∈ inductionOp f g a ↔ ∃ l : List ℕ,
      validRun f g (Nat.unpair a).1 (Nat.unpair a).2 b (fun j => l.getD j 0) := by
  have he : inductionOp f g a = iter f g (Nat.unpair a).1 (Nat.unpair a).2 := by
    simpa using induction_eq f g (Nat.unpair a).1 (Nat.unpair a).2
  rw [he,iter_mem]
  constructor
  · rintro ⟨r,h,h₀,h₁⟩
    let n := (Nat.unpair a).2
    let l := List.ofFn fun j : Fin (n+1) => r j
    have hl : ∀ j ≤ n, l.getD j 0 = r j := by
      intro j hj
      unfold l
      rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos (by omega)]
      rfl
    refine ⟨l,(hl _ le_rfl).trans h,?_,?_⟩
    · dsimp only
      rw [hl 0 (Nat.zero_le _)]
      exact h₀
    · intro j hj
      dsimp only
      rw [hl (j+1) (Nat.succ_le_of_lt hj),hl _ hj.le]
      exact h₁ j hj
  · exact fun ⟨l,hl⟩ => ⟨_,hl⟩

end Oracle
end Effective

end RelativePart

section GraphsPart
namespace Effective
open Nat.Partrec Encodable
open scoped Computability
namespace Oracle

/-! ## The graph of each oracle program is a search for finite evidence -/
variable {A : Type} [Primcodable A] {f g : Family}

theorem bAll {n : A → ℕ} (hn : Primrec n) {p : A × ℕ → Tape → Prop}
    (hp : Search p) : Search fun a x => ∀ i < n a, p (a,i) x := by
  obtain ⟨q,hq,he⟩ := hp
  have h := hq.allList (l := fun a => List.range (n a)) (by fun_prop)
  exact ⟨_,h,fun a x => by simp only [List.mem_range,he]⟩

def Graph (f : Family) := Search fun p : ℕ × ℕ => fun x => p.2 ∈ f x p.1
theorem Graph.pure {u : ℕ → ℕ} (hu : Primrec u) :
    Graph fun _ j => Part.some (u j) := by
  apply (Query.pure (r := fun p : ℕ × ℕ => p.2 = u p.1) (by fun_prop)).search.iff
  intro p x; rw [Part.mem_some_iff]

theorem Graph.read : Graph oracle := by
  have h : Query fun p : ℕ × ℕ => fun x => x p.1 = flag (p.2 = 1) := by
    refine ⟨fun p => lit (p.1,flag (p.2 = 1)),by fun_prop,?_⟩
    intro p x; simp [yes_lit,given]
  apply (h.and (Query.pure (r := fun p => p.2 ≤ 1) (by fun_prop))).search.iff
  intro p x
  rw [oracle,Part.mem_some_iff,bit]
  cases he : x p.1 <;> simp <;> omega

theorem Graph.use (hf : Graph f) {u v : A → ℕ} (hu : Primrec u) (hv : Primrec v) :
    Search fun a x => v a ∈ f x (u a) := Search.pre hf (hu.pair hv)

theorem Graph.pair (hf : Graph f) (hg : Graph g) :
    Graph fun x => pairing (f x) (g x) := by
  have hh := hf.use (u := fun p : ℕ × ℕ => p.1) (v := fun p => (Nat.unpair p.2).1)
    (by fun_prop) (by fun_prop)
  apply (hh.and (hg.use (u := Prod.fst) (v := fun p => (Nat.unpair p.2).2)
    (by fun_prop) (by fun_prop))).iff
  intro p x; exact pair_mem.symm

theorem Graph.comp (hf : Graph f) (hg : Graph g) :
    Graph fun x => composition (f x) (g x) := by
  have hh := hg.use (u := fun p : (ℕ × ℕ) × ℕ => p.1.1) (v := Prod.snd)
    (by fun_prop) (by fun_prop)
  apply (hh.and (hf.use (u := Prod.snd) (v := fun p => p.1.2)
    (by fun_prop) (by fun_prop))).ex.iff
  intro p x; exact (Part.mem_bind_iff (f := g x p.1) (g := f x) (b := p.2)).symm

theorem Graph.rfind (hf : Graph f) : Graph fun x => mu (f x) := by
  have h₀ := hf.use (u := fun p : ℕ × ℕ => Nat.pair p.1 p.2) (v := fun _ => 0)
    (by fun_prop) (by fun_prop)
  have h₁ := hf.use (u := fun p : ((ℕ × ℕ) × ℕ) × ℕ => Nat.pair p.1.1.1 p.1.2)
    (v := Prod.snd) (by fun_prop) (by fun_prop)
  have h₂ := h₁.and (Query.pure (r := fun p => ¬p.2 = 0) (by fun_prop)).search
  exact (h₀.and (bAll Primrec.snd h₂.ex)).iff fun _ _ => mu_mem.symm

theorem Graph.prec (hf : Graph f) (hg : Graph g) :
    Graph fun x => inductionOp (f x) (g x) := by
  let a := fun p : (ℕ × ℕ) × List ℕ => (Nat.unpair p.1.1).1
  let n := fun p : (ℕ × ℕ) × List ℕ => (Nat.unpair p.1.1).2
  have ha : Primrec a := by unfold a; fun_prop
  have hn : Primrec n := by unfold n; fun_prop
  have h := Query.pure (r := fun p : (ℕ × ℕ) × List ℕ => p.2.getD (n p) 0 = p.1.2) (by fun_prop)
  have h₀ := hf.use ha (v := fun p => p.2.getD 0 0) (by fun_prop)
  have h₁ := hg.use (u := fun p : ((ℕ × ℕ) × List ℕ) × ℕ =>
    Nat.pair (a p.1) (Nat.pair p.2 (p.1.2.getD p.2 0)))
    (v := fun p => p.1.2.getD (p.2+1) 0) (by fun_prop) (by fun_prop)
  exact (h.search.and (h₀.and (bAll hn h₁))).ex.iff fun p x =>
    (induction_mem (f := f x) (g := g x) (a := p.1) (b := p.2)).symm

theorem Program.graph (hp : Program f) : Graph f := by
  induction hp with
  | zero => exact Graph.pure (Primrec.const 0)
  | succ => exact Graph.pure Primrec.succ
  | left => exact Graph.pure (u := fun a => (Nat.unpair a).1) (by fun_prop)
  | right => exact Graph.pure (u := fun a => (Nat.unpair a).2) (by fun_prop)
  | read => exact Graph.read
  | pair _ _ ih₁ ih₂ => exact ih₁.pair ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | prec _ _ ih₁ ih₂ => exact ih₁.prec ih₂
  | rfind _ ih => exact ih.rfind

@[fun_prop] theorem toNat_pr : Primrec Bool.toNat := Primrec.dom_bool _

theorem of_turing {x y : Tape} (h : oracle y ≤ᵀ oracle x) : reducible y x := by
  obtain ⟨p,hp,he⟩ := lift_reduction h
  apply (hp.graph.use (u := fun a : Atom => a.1) (v := fun a => a.2.toNat)
    (by fun_prop) (by fun_prop)).reduces
  intro i b
  dsimp only
  rw [he,oracle,Part.mem_some_iff,bit]
  cases b <;> cases y i <;> decide

end Oracle
end Effective

end GraphsPart

section EvaluatePart
namespace Effective
open Nat.Partrec Encodable
open scoped Computability
namespace Oracle

/-! ## Executing finite tests using oracle recursion -/
def Reads (f : Tape → ℕ → ℕ) := Program fun x a => Part.some (f x a)
variable {f g : Tape → ℕ → ℕ}

theorem Reads.prim {u : ℕ → ℕ} (hu : Primrec u) : Reads (fun _ => u) :=
  partrec_constant (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hu))

theorem Reads.oracle : Reads bit := Program.read

theorem Reads.comp (hf : Reads f) (hg : Reads g) : Reads fun x a => f x (g x a) := by
  have he : (fun x => composition (fun i => Part.some (f x i)) (fun i => Part.some (g x i))) =
      fun x j => Part.some (f x (g x j)) := by
    funext x j
    rw [composition,Part.bind_eq_bind,Part.bind_some]
  rw [Reads,← he]
  exact Program.comp hf hg

theorem Reads.post (hf : Reads f) {u : ℕ → ℕ} (hu : Primrec u) :
    Reads fun x a => u (f x a) := (Reads.prim hu).comp hf

theorem Reads.pre (hf : Reads f) {u : ℕ → ℕ} (hu : Primrec u) :
    Reads fun x a => f x (u a) := hf.comp (Reads.prim hu)

theorem Reads.pair (hf : Reads f) (hg : Reads g) :
    Reads fun x a => Nat.pair (f x a) (g x a) := by
  have he : (fun x => pairing (fun i => Part.some (f x i)) (fun i => Part.some (g x i))) =
      fun x j => Part.some (Nat.pair (f x j) (g x j)) := by
    funext x j
    apply Part.eq_some_iff.mpr
    rw [pair_mem,Nat.unpair_pair]
    exact ⟨Part.mem_some _,Part.mem_some _⟩
  rw [Reads,← he]
  exact Program.pair hf hg

theorem Reads.bin (hf : Reads f) (hg : Reads g) {u : ℕ × ℕ → ℕ} (hu : Primrec u) :
    Reads fun x a => u (f x a,g x a) := by
  have h := (hf.pair hg).post (hu.comp Primrec.unpair)
  simpa only [Nat.unpair_pair] using h

theorem Reads.fold (hf : Reads f) (hg : Reads g) (h : Tape → ℕ → ℕ → ℕ)
    (h₀ : ∀ x a, h x a 0 = f x a)
    (hs : ∀ x a n, h x a (n+1) = g x (Nat.pair a (Nat.pair n (h x a n)))) :
    Reads fun x j => h x (Nat.unpair j).1 (Nat.unpair j).2 := by
  have hh : ∀ x a n, iter (fun i => Part.some (f x i)) (fun i => Part.some (g x i)) a n =
      Part.some (h x a n) := by
    intro x a n
    induction n with
    | zero => rw [iter,h₀]
    | succ n ih => rw [iter,ih,Part.bind_some,hs]
  have he : (fun x => inductionOp (fun i => Part.some (f x i)) (fun i => Part.some (g x i))) =
      fun x j => Part.some (h x (Nat.unpair j).1 (Nat.unpair j).2) := by
    funext x j
    rw [← hh,← induction_eq,Nat.pair_unpair]
  rw [Reads,← he]
  exact Program.prec hf hg

def hist (x : Tape) (n : ℕ) := (List.range n).map x

theorem hist_read : Reads fun x n => encode (hist x n) := by
  let init := fun (_ : Tape) (_ : ℕ) => encode ([] : List Bool)
  have hi : Reads init := Reads.prim (Primrec.const _)
  let nxt := fun p : ℕ × ℕ => encode (parse (List Bool) (Nat.unpair (Nat.unpair p.1).2).2 ++
    [flag (p.2 = 1)])
  have hn : Primrec nxt := by unfold nxt; fun_prop
  have h₁ := Reads.oracle.pre (u := fun n => (Nat.unpair (Nat.unpair n).2).1) (by fun_prop)
  have h₂ := (Reads.prim (@Primrec.id ℕ _)).bin h₁ hn
  have hr := hi.fold h₂ (h := fun x _ n => encode (hist x n)) (by intros; simp [hist,init])
    (by
      intro x a n
      change encode (hist x (n+1)) = nxt (_,bit x _)
      simp [nxt,bit,hist,List.range_succ]
      cases he : x n <;> simp [he])
  simpa only [Nat.unpair_pair] using hr.pre (u := fun n => Nat.pair 0 n) (by fun_prop)

theorem hist_bit (x : Tape) {j n : ℕ} (h : j < n) : (hist x n).getD j false = x j := by
  simp [hist,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]

def fires (p : Test × List Bool) := ∃ l ∈ p.1, ∀ a ∈ l, p.2.getD a.1 false = a.2
theorem fires_pr : Check fires := by
  exact Check.anyList (f := @Prod.fst Test (List Bool))
    (p := fun p l => ∀ a ∈ l, p.2.getD a.1 false = a.2)
    Primrec.fst (Check.allList (f := @Prod.snd (Test × List Bool) Clause)
      (p := fun p a => p.1.2.getD a.1 false = a.2) Primrec.snd (by fun_prop))

theorem fires_iff (x : Tape) (u : Test) :
    fires (u,hist x (useOf u)) ↔ yes (given x) u := by
  apply exists_congr
  intro l
  apply and_congr_right
  intro hl
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  change (hist x (useOf u)).getD a.1 false = a.2 ↔ some (x a.1) = some a.2
  rw [hist_bit _ (lt_use hl ha),Option.some.injEq]

end Oracle
end Effective

end EvaluatePart

section RunTestPart
namespace Effective
open Nat.Partrec Encodable
open scoped Computability
namespace Oracle

/-! ## Unbounded search for a successful test -/
def checkTest (u : ℕ → Test) (x : Tape) (j : ℕ) :=
  select (yes (given x) (u j)) (0:ℕ) 1

theorem checkTest_pr {u : ℕ → Test} (hu : Primrec u) : Reads (checkTest u) := by
  let post := fun p : ℕ × ℕ => select (fires (u p.1,parse (List Bool) p.2)) (0:ℕ) 1
  have hpost : Primrec post := by
    apply pselect _ (Primrec.const _) (Primrec.const _)
    exact fires_pr.comp (f := fun p : ℕ × ℕ => (u p.1,parse (List Bool) p.2)) (by fun_prop)
  have hm := hist_read.pre (useOf_pr.comp hu)
  have hn := (Reads.prim (@Primrec.id ℕ _)).bin hm hpost
  simpa only [post,parse_enc,fires_iff,checkTest,id_eq] using hn

theorem checkTest_iff {u : ℕ → Test} {x : Tape} {j : ℕ} :
    checkTest u x j = 0 ↔ yes (given x) (u j) := by
  by_cases h : yes (given x) (u j) <;> simp [checkTest,h]

def waitFor (u : ℕ × ℕ → Test) (x : Tape) : PF :=
  mu (fun j => Part.some (checkTest (fun r => u (Nat.unpair r)) x j))

theorem wait_prog {u : ℕ × ℕ → Test} (hu : Primrec u) : Program (waitFor u) :=
  (Program.rfind (checkTest_pr (hu.comp Primrec.unpair)))

theorem wait_ok {u : ℕ × ℕ → Test} {x : Tape} {j n : ℕ}
    (hn : n ∈ waitFor u x j) : yes (given x) (u (j,n)) := by
  have h₀ := (mu_mem.mp hn).1
  simpa only [Part.mem_some_iff,eq_comm (a := (0:ℕ)),checkTest_iff,Nat.unpair_pair] using h₀

theorem wait_dom {u : ℕ × ℕ → Test} {x : Tape} {j : ℕ} :
    (waitFor u x j).Dom ↔ ∃ n, yes (given x) (u (j,n)) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp h
    exact ⟨n,wait_ok hn⟩
  · rintro ⟨n,hn⟩
    unfold waitFor mu
    rw [Nat.rfind_dom]
    refine ⟨n,?_,?_⟩
    · simp only [Part.map_eq_map,Part.map_some,Part.mem_some_iff,Nat.unpair_pair]
      simp [checkTest,hn]
    · intro m hm
      rw [Part.map_eq_map,Part.map_some]
      trivial

theorem to_turing {x y : Tape} (h : reducible y x) : oracle y ≤ᵀ oracle x := by
  obtain ⟨F,⟨u,hu,hr⟩,he⟩ := h
  let v := fun p : ℕ × ℕ => ask u p.1 p.2
  have hv : Primrec v := by unfold v ask; fun_prop
  have ok : ∀ j b, (∃ n, yes (given x) (u ((j,b),n))) ↔ y j = b := by
    intro j b
    rw [← hr]
    dsimp only
    rw [he]
    exact Option.some.injEq _ _ |> iff_of_eq
  have dom : ∀ j, (waitFor v x j).Dom := by
    intro j
    obtain ⟨n,hn⟩ := (ok j (y j)).mpr rfl
    rw [wait_dom]
    cases h' : y j
    · have hs : sign (2*n) = false := by rw [sign,flag_false]; omega
      exact ⟨2*n,by simpa [v,ask,hs,show 2*n/2 = n by omega,h'] using hn⟩
    · have hs : sign (2*n+1) = true := by rw [sign,flag_true]; omega
      exact ⟨2*n+1,by simpa [v,ask,hs,show (2*n+1)/2 = n by omega,h'] using hn⟩
  let out := fun (_ : Tape) n => Part.some (sign n).toNat
  have hout : Program out := Reads.prim (toNat_pr.comp sign_pr)
  have hc := (hout.comp (wait_prog hv)).run x
  have eq : composition (out x) (waitFor v x) = oracle y := by
    funext j
    obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp (dom j)
    have hv' : y j = sign n := (ok j _).mp ⟨n/2,wait_ok hn⟩
    rw [composition,Part.bind_eq_bind,Part.eq_some_iff.mpr hn,Part.bind_some]
    simp [oracle,bit,hv',out]
  exact eq ▸ hc

theorem agrees (x y : Tape) : reducible y x ↔ oracle y ≤ᵀ oracle x :=
  ⟨to_turing,of_turing⟩

end Oracle
end Effective

end RunTestPart

section TuringPart
namespace Effective
open Nat.Partrec Encodable
open scoped Computability
namespace Oracle

/-! ## The statement in mathlib's Turing degrees -/
def degree (x : Tape) : TuringDegree := toAntisymmetrization TuringReducible (oracle x)

variable {x y : Tape}
theorem le_iff : degree x ≤ degree y ↔ reducible x y := (agrees _ _).symm
theorem lt_iff : degree x < degree y ↔ strictlyBelow x y := by
  rw [lt_iff_le_not_ge,le_iff,le_iff,strictlyBelow]
theorem eq_iff : degree x = degree y ↔ sameDegree x y := by
  rw [le_antisymm_iff,le_iff,le_iff,sameDegree]

end Oracle
end Effective
end TuringPart
end MartinArchiveChecks

open MeasureTheory Set Filter TopologicalSpace MartinArchiveChecks
open scoped ENNReal Topology Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace RandomJoin

abbrev Cube (I : Type) := I → Bool
def half : UnitInt := ⟨1/2, by constructor <;> norm_num⟩
def fair (I : Type) : Measure (Cube I) := Bits.law (fun _ => half)
instance fair_prob (I : Type) : IsProbabilityMeasure (fair I) := by
  unfold fair
  infer_instance

section Integrals
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem pmp_int {R : X → Y} (hp : MeasurePreserving R μ ν)
    {f : Y → ℝ} (hf : Measurable f) :
    ∫ x, f (R x) ∂μ = ∫ x, f x ∂ν := by
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,hp.map_eq]

theorem pmp_cancel {R : X → X} (hp : MeasurePreserving R μ μ)
    {f : X → ℝ} (hf : Measurable f) (hs : ∀ x, f (R x) = - f x) :
    ∫ x, f x ∂μ = 0 := by
  have h := pmp_int hp hf
  simp_rw [hs,integral_neg] at h
  linarith

theorem compact_int [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end Integrals

section Fair
variable {I : Type}
def char (s : Finset I) (x : Cube I) : ℝ := Bits.chi (fun _ => half) s x

theorem char_ct (s : Finset I) : Continuous (char s) := Bits.chi_cont _ _

def plus (x y : Cube I) : Cube I := fun i => x i ^^ y i
def singleton (i : I) : Cube I := fun j => decide (j = i)

theorem plus_ct {X : Type} [TopologicalSpace X] {x y : X → Cube I}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun u => plus (x u) (y u)) := by
  refine continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 ^^ p.2)).comp
    (((continuous_apply i).comp hx).prodMk ((continuous_apply i).comp hy))

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem char_plus (s : Finset I) (w x : Cube I) :
    char s (plus w x) = (∏ i ∈ s, sign (w i)) * char s x := by
  unfold char Bits.chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [plus]
  cases w i <;> cases x i <;> norm_num [sign,Bits.center,Bits.digit,half]

theorem char_flip (s : Finset I) (i : I) (x : Cube I) :
    char s (plus (singleton i) x) = if i ∈ s then -char s x else char s x := by
  rw [char_plus]
  by_cases h : i ∈ s
  · rw [Finset.prod_eq_single_of_mem i h (by
        intro j _ hj
        simp [sign,singleton,hj])]
    simp [singleton,sign,h]
  · rw [Finset.prod_eq_one (by
        intro j hj
        have hn : j ≠ i := fun e => h (e ▸ hj)
        simp [sign,singleton,hn])]
    simp [h]

theorem char_toggle {s : Finset I} {x y : Cube I} {i : I} (hi : i ∈ s)
    (h : ∀ j ∈ s, y j = if j = i then !(x j) else x j) : char s y = -char s x := by
  have he := char_flip s i x
  rw [if_pos hi] at he
  rw [← he]
  unfold char Bits.chi
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [h j hj]
  by_cases e : j = i <;> simp [plus,singleton,e]

variable [Countable I]
theorem pmp_fair {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {R : X → Cube I} (hm : Measurable R)
    (hz : ∀ s : Finset I, s ≠ ∅ → ∫ x, char s (R x) ∂μ = 0) :
    MeasurePreserving R μ (fair I) := by
  haveI := isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  refine ⟨hm,equal_on_clopens fun E he => ?_⟩
  obtain ⟨s,hs⟩ := Bits.indicator_depends he
  obtain ⟨c,_,hc⟩ := Bits.expand_bits s _ hs
  let p := fun (_ : I) => half
  rw [← integral_indicator_one he.isOpen.measurableSet,
      ← integral_indicator_one he.isOpen.measurableSet]
  have eq : (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂fair I) = c p ∅ :=
    Bits.mean_constant p _ (D := s.powerset) (by simp) (hc p)
  change (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂Measure.map R μ) = _
  refine Eq.trans ?_ eq.symm
  have hc' : ∀ x, E.indicator (fun _ => (1:ℝ)) x = ∑ t ∈ s.powerset, c p t * char t x := hc p
  simp_rw [hc']
  rw [integral_finset_sum _ (fun t _ => (compact_int (char_ct t)).const_mul (c p t)),
    Finset.sum_eq_single_of_mem ∅ (by simp)]
  · simp [char,Bits.chi,integral_const]
  · intro t _ ht
    rw [integral_const_mul,integral_map hm.aemeasurable
      (char_ct t).measurable.aestronglyMeasurable,hz t ht,mul_zero]

theorem pmp_plus (w : Cube I) : MeasurePreserving (plus w) (fair I) (fair I) := by
  refine pmp_fair (plus_ct continuous_const continuous_id).measurable fun s hs => ?_
  simp_rw [char_plus,integral_const_mul]
  rw [show (∫ x, char s x ∂fair I) = 0 from Bits.chi_mean _ _ hs,mul_zero]

theorem pmp_tri {J : Type} [Countable J] {R : Cube J → Cube I} (hm : Measurable R)
    (h : ∀ s : Finset I, s.Nonempty → ∃ i ∈ s, ∃ k : J, ∀ x j, j ∈ s →
      R (plus (singleton k) x) j = if j = i then !(R x j) else R x j) :
    MeasurePreserving R (fair J) (fair I) := by
  refine pmp_fair hm fun s hs => ?_
  obtain ⟨i,hi,k,hk⟩ := h s (Finset.nonempty_iff_ne_empty.mpr hs)
  exact pmp_cancel (pmp_plus (singleton k)) ((char_ct s).measurable.comp hm)
    fun x => char_toggle hi (hk x)

end Fair

/-! ## Averaging on probability spaces -/
section Averages
variable {I J : Type} [Fintype I] [Fintype J]

def avg (f : I → ℝ) := (∑ i, f i) / (Fintype.card I : ℝ)

theorem avg_prod (f : I × J → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev, mul_assoc]

theorem avg_add (f g : I → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

theorem avg_sub (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg,Finset.sum_sub_distrib,sub_div]

theorem avg_const [Nonempty I] (a : ℝ) : avg (fun _ : I => a) = a := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,mul_div_cancel_left₀ _ h]

theorem avg_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_sq [Nonempty I] (f : I → ℝ) :
    avg f ^ 2 ≤ avg (fun i => f i ^ 2) := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc
  unfold avg
  rw [div_pow,div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_right hc hp.le]

def mix {X : Type} (R : I → X → X) (f : X → ℝ) (x : X) := avg (fun i => f (R i x))

theorem mix_mix {X : Type} (R : I → X → X) (S : J → X → X) (f : X → ℝ) :
    mix (fun p : I × J => S p.2 ∘ R p.1) f = mix R (mix S f) := by
  funext x
  simp only [mix,avg_prod,Function.comp_apply]

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

def energy (μ : Measure X) (f : X → ℝ) := ∫ x, f x ^ 2 ∂μ

theorem energy_nn (μ : Measure X) (f : X → ℝ) : 0 ≤ energy μ f :=
  integral_nonneg fun _ => sq_nonneg _

theorem energy_pres {R : X → Y} (hp : MeasurePreserving R μ ν)
    {f : Y → ℝ} (hf : Measurable f) :
    energy μ (f ∘ R) = energy ν f :=
  pmp_int hp (hf.pow_const 2)

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem avg_ct {f : I → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => avg (fun i => f i x)) :=
  (continuous_finset_sum _ (fun i _ => hf i)).div_const _

theorem mix_ct {R : I → X → X} (hr : ∀ i, Continuous (R i))
    {f : X → ℝ} (hf : Continuous f) : Continuous (mix R f) :=
  avg_ct fun i => hf.comp (hr i)

theorem energy_avg [Nonempty I] {f : I → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    energy μ (fun x => avg (fun i => f i x)) ≤ avg (fun i => energy μ (f i)) := by
  have h := fun i => (hf i).pow 2
  unfold energy
  apply (integral_mono (compact_int ((avg_ct hf).pow 2)) (compact_int (avg_ct h))
    (fun x => avg_sq (fun i => f i x))).trans
  unfold avg
  rw [integral_div,integral_finset_sum _ (fun i _ => compact_int (h i))]

theorem energy_mix [Nonempty I] {R : I → X → X} (hr : ∀ i, Continuous (R i))
    (hp : ∀ i, MeasurePreserving (R i) μ μ) {f : X → ℝ} (hf : Continuous f) :
    energy μ (mix R f) ≤ energy μ f := by
  apply (energy_avg (μ := μ) (fun i => hf.comp (hr i))).trans
  simp_rw [fun i => energy_pres (hp i) hf.measurable,avg_const]
  exact le_rfl

theorem energy_pair {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    energy μ (fun x => f x + g x) ≤ 2 * (energy μ f + energy μ g) := by
  unfold energy
  rw [← integral_add (compact_int (hf.pow 2)) (compact_int (hg.pow 2)),← integral_const_mul]
  refine integral_mono (compact_int ((hf.add hg).pow 2))
    (compact_int (continuous_const.mul ((hf.pow 2).add (hg.pow 2)))) ?_
  intro x
  simp only
  nlinarith [sq_nonneg (f x - g x)]

theorem cross_sum {A B : Type} (a : Finset A) (b : Finset B)
    {f : A → X → ℝ} {g : B → X → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (∫ x, (∑ i ∈ a, f i x) * (∑ j ∈ b, g j x) ∂μ)
      = ∑ i ∈ a, ∑ j ∈ b, ∫ x, f i x * g j x ∂μ := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum a (fun i _ => compact_int
    (continuous_finset_sum _ fun j _ => (hf i).mul (hg j)))]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finset_sum b (fun j _ => compact_int ((hf i).mul (hg j)))

theorem energy_orth {A : Type} (a : Finset A) {f : A → X → ℝ}
    (hf : ∀ i, Continuous (f i))
    (ho : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (∫ x, f i x * f j x ∂μ) = 0) :
    energy μ (fun x => ∑ i ∈ a, f i x) = ∑ i ∈ a, energy μ (f i) := by
  simp only [energy,pow_two]
  rw [cross_sum a a hf hf]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_eq_single_of_mem i hi (fun j hj he => ho i hi j hj (Ne.symm he))

theorem energy_avg_orth [Nonempty I] {f : I → X → ℝ} (hf : ∀ i, Continuous (f i))
    (ho : ∀ i j, i ≠ j → (∫ x, f i x * f j x ∂μ) = 0)
    {q : ℝ} (hq : ∀ i, energy μ (f i) = q) :
    energy μ (fun x => avg (fun i => f i x)) = q / Fintype.card I := by
  have h := energy_orth Finset.univ hf (μ := μ) (fun i _ j _ => ho i j)
  simp only [energy,avg,div_pow] at *
  rw [integral_div,h]
  simp_rw [hq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

end Averages

/-! ## An affine walk on two tapes -/
namespace Affine
abbrev Index := Bool × ℕ
abbrev U := Cube Index
abbrev Char := Finset Index
abbrev ν := fair Index

def delay (q : Bool) (k : ℕ) (u : U) : U :=
  fun p => if p.1 = q ∧ k ≤ p.2 then u (!q,p.2-k) else false

def shear (q : Bool) (k : ℕ) (u : U) := plus (delay q k u) u

theorem delay_ct (q : Bool) (k : ℕ) : Continuous (delay q k) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1 = q ∧ k ≤ p.2
  · simp only [delay,if_pos h]
    exact continuous_apply _
  · simp only [delay,if_neg h]
    exact continuous_const

theorem shear_ct (q : Bool) (k : ℕ) : Continuous (shear q k) :=
  plus_ct (delay_ct q k) continuous_id

theorem shear_twice (q : Bool) (k : ℕ) (u : U) : shear q k (shear q k u) = u := by
  funext p
  simp only [shear,plus,delay]
  by_cases h : p.1 = q ∧ k ≤ p.2 <;> simp [h]

theorem shear_flip (q : Bool) (k n : ℕ) (u : U) :
    shear q k (plus (singleton (q,n)) u) =
      plus (singleton (q,n)) (shear q k u) := by
  funext p
  simp only [shear,plus,delay,singleton]
  by_cases h : p.1 = q ∧ k ≤ p.2 <;> simp [h]
  rw [← Bool.xor_assoc, Bool.xor_comm (u _) _, Bool.xor_assoc]

theorem shear_flip' (q : Bool) (k n : ℕ) (u : U) :
    shear q k (plus (singleton (!q,n)) u) =
      plus (singleton (q,n+k)) (plus (singleton (!q,n)) (shear q k u)) := by
  funext p
  rcases p with ⟨i,j⟩
  by_cases hi : i = q
  · subst i
    by_cases h : k ≤ j
    · have e : j-k = n ↔ j = n+k := by omega
      simp [shear,plus,delay,singleton,h,e,Bool.xor_assoc]
    · have e : j ≠ n+k := by omega
      simp [shear,plus,delay,singleton,h,e]
  · simp [shear,plus,delay,singleton,hi]

theorem shear_pmp (q : Bool) (k : ℕ) :
    MeasurePreserving (shear q k) ν ν := by
  refine pmp_tri (shear_ct q k).measurable fun s hs => ?_
  by_cases h : ∃ n, (q,n) ∈ s
  · obtain ⟨n,hn⟩ := h
    refine ⟨(q,n),hn,(q,n),fun x j _ => ?_⟩
    rw [shear_flip]
    by_cases e : j = (q,n) <;> simp [plus,singleton,e]
  · obtain ⟨⟨i,n⟩,hn⟩ := hs
    have hi : i = !q := by
      have he : i ≠ q := fun e => h ⟨n,by rwa [← e]⟩
      cases i <;> cases q <;> simp_all
    subst i
    refine ⟨(!q,n),hn,(!q,n),fun x j hj => ?_⟩
    have hne : j ≠ (q,n+k) := fun e => h ⟨n+k, e ▸ hj⟩
    rw [shear_flip']
    by_cases e : j = (!q,n)
    · rw [e]
      simp [plus,singleton]
    · simp [plus,singleton,e,hne]

def toggles (s : Char) (k i : ℕ) := ¬ ((false,i+k) ∈ s ↔ (true,i) ∈ s)

def Good (s : Char) (k : ℕ) := ∃ n : ℕ, toggles s k n ∧
  (∀ i < n, ¬toggles s k i) ∧ (∀ i ≤ n, (false,i) ∉ s)

def Deep (K : ℕ) (s : Char) := s ≠ ∅ ∧ ∀ i ∈ s, 2*K < i.2

theorem bad_unique {s : Char} {K k l : ℕ} (hs : Deep K s)
    (hk : 0 < k) (hl : 0 < l) (dk : k ≤ K) (dl : l ≤ K)
    (hbk : ¬Good s k) (hbl : ¬Good s l) : k = l := by
  have first : ∀ d, ¬Good s d → ∀ m, toggles s d m → ∃ i ≤ m, (false,i) ∈ s := by
    intro d hd m hm
    by_contra! hh
    have hex : ∃ n, toggles s d n := ⟨m,hm⟩
    exact hd ⟨Nat.find hex,Nat.find_spec hex,fun i hi => Nat.find_min hex hi,
      fun i hi => hh i (hi.trans (Nat.find_min' hex hm))⟩
  have hx : ∃ i, (false,i) ∈ s := by
    obtain ⟨⟨b,i⟩,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs.1
    cases b
    · exact ⟨_,hi⟩
    · by_contra! hn
      obtain ⟨j,_,hj⟩ := first k hbk i (by simp [toggles,hi,hn])
      exact hn j hj
  let m := Nat.find hx
  have hmin : ∀ i < m, (false,i) ∉ s := fun _ hi => Nat.find_min hx hi
  have hm : (false,m) ∈ s := Nat.find_spec hx
  have corr : ∀ d, ¬Good s d → ∀ j < m, (false,j+d) ∈ s ↔ (true,j) ∈ s := by
    intro d hd j hj
    by_contra hn
    obtain ⟨i,hi,he⟩ := first d hd j hn
    exact hmin i (hi.trans_lt hj) he
  have minD : 2*K < m := hs.2 _ hm
  have hk' : (true,m-k) ∈ s := (corr k hbk (m-k) (by omega)).mp (by rwa [Nat.sub_add_cancel (by omega : k ≤ m)])
  have hl' : (true,m-l) ∈ s := (corr l hbl (m-l) (by omega)).mp (by rwa [Nat.sub_add_cancel (by omega : l ≤ m)])
  have h₁ := (corr l hbl (m-k) (by omega)).mpr hk'
  have h₂ := (corr k hbk (m-l) (by omega)).mpr hl'
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact hmin _ (by omega : m-l+k < m) h₂
  · exact hmin _ (by omega : m-k+l < m) h₁

def twin (k l : ℕ) : U → U := shear false k ∘ shear true l

theorem twin_ct (k l : ℕ) : Continuous (twin k l) :=
  (shear_ct false k).comp (shear_ct true l)

theorem twin_pmp (k l : ℕ) : MeasurePreserving (twin k l) ν ν :=
  (shear_pmp false k).comp (shear_pmp true l)

def response (s : Char) (k l : ℕ) (p : Index) : Prop :=
  if p.1 then toggles s k p.2 else ¬ ((false,p.2) ∈ s ↔ toggles s k (p.2+l))

theorem sign_one (s : Char) (k n : ℕ) (u : U) :
    char s (shear false k (plus (singleton (true,n)) u)) =
    if toggles s k n then -char s (shear false k u) else char s (shear false k u) := by
  have e := shear_flip' false k n u
  simp only [Bool.not_false] at e
  rw [e]
  simp only [Bool.not_false,char_flip,toggles]
  by_cases h : (false,n+k) ∈ s <;> by_cases j : (true,n) ∈ s <;> simp [h,j]

theorem sign_twin (s : Char) (k l : ℕ) (p : Index) (u : U) :
    char s (twin k l (plus (singleton p) u)) =
    if response s k l p then -char s (twin k l u) else char s (twin k l u) := by
  rcases p with ⟨b,n⟩
  simp only [twin, Function.comp_apply,response]
  cases b
  · have e := shear_flip' true l n u
    simp only [Bool.not_true] at e
    rw [e]
    simp only [Bool.not_true, sign_one,shear_flip,char_flip]
    by_cases h : (false,n) ∈ s <;> by_cases j : toggles s k (n+l) <;> simp [h,j]
  · rw [shear_flip]
    exact sign_one s k n _

theorem response_unique {s : Char} {k l K : ℕ} (hs : Deep K s) (hk : k ≤ K)
    (hg : Good s k) (hl : l ≤ K) :
    ∃ m, response s k l (true,m+l) ∧ (∀ n < m+l, ¬response s k l (true,n)) ∧
         response s k l (false,m) ∧ (∀ n < m, ¬response s k l (false,n)) := by
  obtain ⟨n,ht,hn,ha⟩ := hg
  have big : K < n := by
    by_contra! hb
    apply ht
    constructor
    · intro h
      have hh : 2*K < n+k := hs.2 _ h
      omega
    · intro h
      have hh : 2*K < n := hs.2 _ h
      omega
  refine ⟨n-l,?_⟩
  have eq : n-l+l = n := Nat.sub_add_cancel (by omega)
  simp only [response,eq,Bool.true_eq_false,if_false,if_true]
  refine ⟨ht,hn,?_,?_⟩
  · simp [ha _ (by omega : n-l ≤ n),ht]
  · intro i hi
    simp [ha i (by omega),hn (i+l) (by omega)]

theorem twin_cross {s t : Char} {k l j K : ℕ} (hs : Deep K s) (ht : Deep K t)
    (hsg : Good s k) (htg : Good t k) (hk : k ≤ K) (hl : l ≤ K) (hj : j ≤ K)
    (hne : l ≠ j) :
    (∫ x, char s (twin k l x) * char t (twin k j x) ∂ν) = 0 := by
  have hd : ∃ p, ¬(response s k l p ↔ response t k j p) := by
    by_contra! he
    obtain ⟨a,hsa,hsa',hsb,hsb'⟩ := response_unique hs hk hsg hl
    obtain ⟨b,hta,hta',htb,htb'⟩ := response_unique ht hk htg hj
    have h₁ : ¬a < b := fun h => htb' a h ((he _).mp hsb)
    have h₂ : ¬b < a := fun h => hsb' b h ((he _).mpr htb)
    have h₃ : ¬a+l < b+j := fun h => hta' _ h ((he _).mp hsa)
    have h₄ : ¬b+j < a+l := fun h => hsa' _ h ((he _).mpr hta)
    omega
  obtain ⟨p,hp⟩ := hd
  refine pmp_cancel (pmp_plus (singleton p))
    (((char_ct s).comp (twin_ct k l)).mul ((char_ct t).comp (twin_ct k j))).measurable ?_
  intro x
  simp only [Function.comp_apply,sign_twin]
  by_cases h : response s k l p <;> simp [h] at hp <;> simp [h,hp]

def poly (a : Finset Char) (c : Char → ℝ) (x : U) :=
  ∑ s ∈ a, c s * char s x

theorem poly_ct (a : Finset Char) (c : Char → ℝ) : Continuous (poly a c) :=
  continuous_finset_sum _ (fun s _ => continuous_const.mul (char_ct s))

def mass (c : Char → ℝ) (s : Char) := energy ν (fun x => c s * char s x)

theorem poly_energy (a : Finset Char) (c : Char → ℝ) :
    energy ν (poly a c) = ∑ s ∈ a, mass c s := by
  refine energy_orth a (fun s => continuous_const.mul (char_ct s)) ?_
  intro i _ j _ h
  simp_rw [show ∀ x, c i * char i x * (c j * char j x) =
    c i * c j * (char i x * char j x) from fun _ => by ring,integral_const_mul]
  have he : (∫ x, char i x * char j x ∂ν) = 0 := by
    simpa only [if_neg h] using Bits.chi_cross (fun _ => half) i j
  rw [he,mul_zero]

theorem poly_mono {a b : Finset Char} (h : a ⊆ b) (c : Char → ℝ) :
    energy ν (poly a c) ≤ energy ν (poly b c) := by
  rw [poly_energy,poly_energy]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun s _ _ => energy_nn _ _)

theorem poly_cross {a : Finset Char} {k l j K : ℕ} (hd : ∀ s ∈ a, Deep K s)
    (hg : ∀ s ∈ a, Good s k) (hk : k ≤ K) (hl : l ≤ K) (hj : j ≤ K)
    (hne : l ≠ j) (c : Char → ℝ) :
    (∫ x, poly a c (twin k l x) * poly a c (twin k j x) ∂ν) = 0 := by
  unfold poly
  rw [cross_sum a a (f := fun s x => c s * char s (twin k l x))
    (g := fun s x => c s * char s (twin k j x))
    (fun s => continuous_const.mul ((char_ct s).comp (twin_ct k l)))
    (fun s => continuous_const.mul ((char_ct s).comp (twin_ct k j)))]
  refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
  simp_rw [show ∀ x, c s * char s (twin k l x) * (c t * char t (twin k j x)) =
    c s * c t * (char s (twin k l x) * char t (twin k j x)) from fun _ => by ring,
    integral_const_mul,twin_cross (hd s hs) (hd t ht) (hg s hs) (hg t ht) hk hl hj hne,
    mul_zero]

abbrev Mask (K : ℕ) := Bool × Fin (2*K+1) → Bool
def mask {K : ℕ} (m : Mask K) : U := fun p =>
  if h : p.2 < 2*K+1 then m (p.1,⟨p.2,h⟩) else false

def slide {K : ℕ} (m : Mask K) : U → U := plus (mask m)

theorem slide_ct {K : ℕ} (m : Mask K) : Continuous (slide m) :=
  plus_ct continuous_const continuous_id

theorem slide_pmp {K : ℕ} (m : Mask K) : MeasurePreserving (slide m) ν ν :=
  pmp_plus _

theorem slide_kill (K : ℕ) (s : Char) (hs : s ≠ ∅) (u : U) :
    mix (@slide K) (char s) u = if Deep K s then char s u else 0 := by
  by_cases hd : Deep K s
  · have he : ∀ m : Mask K, char s (slide m u) = char s u := by
      intro m
      rw [slide,char_plus,Finset.prod_eq_one,one_mul]
      intro i hi
      have h : ¬i.2 < 2*K+1 := by have := hd.2 i hi; omega
      simp [mask,h,sign]
    simp_rw [if_pos hd,mix,he,avg_const]
  · rw [if_neg hd]
    obtain ⟨⟨b,n⟩,hmem,hle⟩ : ∃ i ∈ s, i.2 ≤ 2*K := by
      by_contra! hh
      exact hd ⟨hs,hh⟩
    have hn : n < 2*K+1 := Nat.lt_succ_of_le hle
    let r := (b,(⟨n,hn⟩ : Fin (2*K+1)))
    let τ : Mask K → Mask K := plus (singleton r)
    have ht : Function.Involutive τ := by
      intro x
      funext i
      simp [τ,plus]
    have hτ : ∀ m : Mask K, slide (τ m) u = plus (singleton (b,n)) (slide m u) := by
      intro m
      funext p
      rcases p with ⟨q,j⟩
      by_cases hj : j < 2*K+1
      · simp [slide,plus,mask,hj,τ,singleton,r,Bool.xor_assoc,Fin.ext_iff]
      · have hne : j ≠ n := by omega
        simp [slide,plus,mask,hj,singleton,hne]
    have hh : ∀ m : Mask K, char s (slide ((ht.toPerm τ) m) u) = -char s (slide m u) := by
      intro m
      change char s (slide (τ m) u) = _
      rw [hτ,char_flip,if_pos hmem]
    have h0 := Equiv.sum_comp (ht.toPerm τ) (fun m => char s (slide m u))
    simp_rw [hh,Finset.sum_neg_distrib] at h0
    unfold mix avg
    rw [show (∑ m : Mask K, char s (slide m u)) = 0 by linarith,zero_div]

theorem slide_rep (K : ℕ) {f : U → ℝ} {a : Char} (hf : Bits.depends f a)
    (hz : (∫ u, f u ∂ν) = 0) :
    ∃ b : Finset Char, ∃ c, (∀ s ∈ b, Deep K s) ∧ mix (@slide K) f = poly b c := by
  obtain ⟨c,_,hc⟩ := Bits.expand_bits a f hf
  let p := fun (_ : Index) => half
  have h0 : c p ∅ = 0 := (Bits.mean_constant p _ (D := a.powerset) (by simp) (hc p)).symm.trans hz
  refine ⟨a.powerset.filter (Deep K),c p,fun _ hs => (Finset.mem_filter.mp hs).2,?_⟩
  funext u
  have he : ∀ x, f x = ∑ s ∈ a.powerset, c p s * char s x := hc p
  simp only [mix,avg,he,poly]
  rw [Finset.sum_comm,Finset.sum_div,Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = ∅
  · subst s
    simp [h0]
  · rw [← Finset.mul_sum,mul_div_assoc]
    change c p s * mix (@slide K) (char s) u = _
    rw [slide_kill K s hs u]
    split <;> simp

def ok {K : ℕ} (a : Finset Char) (k : Fin K) := a.filter fun s => Good s (k.val+1)
def bad {K : ℕ} (a : Finset Char) (k : Fin K) := a.filter fun s => ¬Good s (k.val+1)

theorem bad_bound {K : ℕ} {a : Finset Char} (hd : ∀ s ∈ a, Deep K s) (c : Char → ℝ) :
    ∑ k : Fin K, energy ν (poly (bad a k) c) ≤ energy ν (poly a c) := by
  simp only [poly_energy,bad,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s hs => ?_
  by_cases h : ∃ k : Fin K, ¬Good s (k.val+1)
  · obtain ⟨l,hl⟩ := h
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l),if_pos hl]
    intro k _ hne
    have hh : Good s (k.val+1) := by
      by_contra hn
      have he := bad_unique (hd s hs) (Nat.succ_pos k.val) (Nat.succ_pos l.val)
        k.isLt l.isLt hn hl
      exact hne (Fin.ext (Nat.succ.inj he))
    simp [hh]
  · push_neg at h
    simp only [h,not_true_eq_false,if_false,Finset.sum_const_zero]
    exact energy_nn _ _

def pair {K : ℕ} (p : Fin K × Fin K) := twin (p.1.val+1) (p.2.val+1)

theorem pair_bound {K : ℕ} [NeZero K] {a : Finset Char} (hd : ∀ s ∈ a, Deep K s)
    (c : Char → ℝ) :
    energy ν (mix (@pair K) (poly a c)) ≤ 4 * energy ν (poly a c) / K := by
  let R := fun (k l : Fin K) => twin (k.val+1) (l.val+1)
  let G := fun k : Fin K => mix (R k) (poly (ok a k) c)
  let B := fun k : Fin K => mix (R k) (poly (bad a k) c)
  have hr : ∀ k l, Continuous (R k l) := fun _ _ => twin_ct _ _
  have hp : ∀ k l, MeasurePreserving (R k l) ν ν := fun _ _ => twin_pmp _ _
  have hg : ∀ k, Continuous (G k) := fun k => mix_ct (hr k) (poly_ct _ _)
  have hb : ∀ k, Continuous (B k) := fun k => mix_ct (hr k) (poly_ct _ _)
  have eq : mix (@pair K) (poly a c) = fun x =>
      avg (fun k => G k x) + avg (fun k => B k x) := by
    funext x
    simp only [G,B,mix,avg_prod,← avg_add,pair,R,poly,ok,bad,
      Finset.sum_filter_add_sum_filter_not]
  have h1 : energy ν (fun x => avg (fun k => G k x)) ≤ energy ν (poly a c) / K := by
    apply (energy_avg hg).trans
    rw [← avg_const (I := Fin K) (energy ν (poly a c) / K)]
    refine avg_le fun k => ?_
    have hx : ∀ l, Continuous (poly (ok a k) c ∘ R k l) :=
      fun l => (poly_ct _ _).comp (hr k l)
    have hc : ∀ l j, l ≠ j → (∫ x, (poly (ok a k) c ∘ R k l) x *
        (poly (ok a k) c ∘ R k j) x ∂ν) = 0 := by
      intro l j he
      exact poly_cross (a := ok a k) (fun s hs => hd _ (Finset.mem_filter.mp hs).1)
        (fun s hs => (Finset.mem_filter.mp hs).2) k.isLt l.isLt j.isLt
        (fun h => he (Fin.ext (Nat.succ.inj h))) c
    have he := energy_avg_orth hx hc (fun l => energy_pres (hp k l) (poly_ct _ _).measurable)
    rw [Fintype.card_fin] at he
    exact he.le.trans (div_le_div_of_nonneg_right (poly_mono (Finset.filter_subset _ _) c)
      (Nat.cast_nonneg _))
  have h2 : energy ν (fun x => avg (fun k => B k x)) ≤ energy ν (poly a c) / K := by
    apply (energy_avg hb).trans
    apply (avg_le (fun k => energy_mix (hr k) (hp k) (poly_ct (bad a k) c))).trans
    unfold avg
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right (bad_bound hd c) (Nat.cast_nonneg _)
  rw [eq]
  apply (energy_pair (avg_ct hg) (avg_ct hb)).trans
  rw [mul_div_assoc]
  linarith

abbrev Step (K : ℕ) := (Fin K × Fin K) × Mask K
def walk {K : ℕ} (p : Step K) := slide p.2 ∘ pair p.1

theorem walk_ct {K : ℕ} (p : Step K) : Continuous (walk p) :=
  (slide_ct _).comp (twin_ct _ _)

theorem walk_pmp {K : ℕ} (p : Step K) : MeasurePreserving (walk p) ν ν :=
  (slide_pmp _).comp (twin_pmp _ _)

theorem walk_bound (K : ℕ) [NeZero K] {f : U → ℝ} {s : Char}
    (hf : Bits.depends f s) (hc : Continuous f) (hz : (∫ u, f u ∂ν) = 0) :
    energy ν (mix (@walk K) f) ≤ 4 * energy ν f / K := by
  obtain ⟨b,c,hd,he⟩ := slide_rep K hf hz
  unfold walk
  rw [mix_mix,he]
  apply (pair_bound hd c).trans
  rw [← he]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (energy_mix slide_ct slide_pmp hc) (by norm_num))
    (Nat.cast_nonneg _)
end Affine

/-! ## Upper unitriangular matrices

Coordinate (i,t) codes entry (i,i+1+t). Diagonal ones are omitted.
-/
namespace Matrix
abbrev Pos := ℕ × ℕ
abbrev H := Cube Pos
abbrev ρ := fair Pos
def row (i : ℕ) (h : H) : Tape := fun t => h (i,t)
def head (v : Tape) : Tape := fun t => if t = 0 then true else v (t-1)
def par (f : Tape) : ℕ → Bool
  | 0 => false
  | n+1 => par f n ^^ f n

theorem par_congr {f g : Tape} {n : ℕ} (he : ∀ i < n, f i = g i) : par f n = par g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [par,par,ih (fun i hi => he i (by omega)),he n (by omega)]

theorem par_head (f : Tape) (n : ℕ) :
    par f (n+1) = (f 0 ^^ par (fun i => f (i+1)) n) := by
  induction n with
  | zero => simp [par]
  | succ n ih => rw [par,ih,par.eq_2 _ n,Bool.xor_assoc]

theorem par_add (f g : Tape) (n : ℕ) :
    par (fun i => f i ^^ g i) n = (par f n ^^ par g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [par,par.eq_2 f n,par.eq_2 g n,ih,Bool.xor_assoc,
        Bool.xor_left_comm (par g n),← Bool.xor_assoc]

theorem bool_ct {X : Type} [TopologicalSpace X] {f g : X → Bool}
    (op : Bool → Bool → Bool) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => op (f x) (g x)) :=
  (continuous_of_discreteTopology (f := fun p : Bool × Bool => op p.1 p.2)).comp
    (hf.prodMk hg)

theorem par_ct {X : Type} [TopologicalSpace X] {f : X → Tape}
    (hf : ∀ i, Continuous fun x => f x i) (n : ℕ) : Continuous fun x => par (f x) n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact bool_ct Bool.xor ih (hf n)

def cross (k : H) (i : ℕ) (x : Tape) (t : ℕ) :=
  par (fun l => x l && k (i+1+l,t-1-l)) t
def bend (k : H) (i : ℕ) (x : Tape) : Tape := fun t => x t ^^ cross k i x t
def mul (h k : H) : H := fun p => k p ^^ bend k p.1 (row p.1 h) p.2

theorem mul_ct : Continuous (fun p : H × H => mul p.1 p.2) := by
  refine continuous_pi fun ⟨i,t⟩ => ?_
  exact bool_ct Bool.xor ((continuous_apply _).comp continuous_snd)
    (bool_ct Bool.xor ((continuous_apply _).comp continuous_fst)
      (par_ct (fun _ => bool_ct Bool.and ((continuous_apply _).comp continuous_fst)
        ((continuous_apply _).comp continuous_snd)) t))

theorem bend_add (k : H) (i : ℕ) (x y : Tape) :
    bend k i (plus x y) = plus (bend k i x) (bend k i y) := by
  funext t
  simp only [bend,cross,plus,Bool.and_xor_distrib_right,par_add]
  rw [Bool.xor_assoc,Bool.xor_left_comm (y t),← Bool.xor_assoc]

theorem bend_head (k h : H) (i : ℕ) :
    bend k i (head (row (i+1) h)) = head (row (i+1) (mul h k)) := by
  funext t
  cases t with
  | zero => simp [bend,head,cross,par]
  | succ t =>
    simp only [bend,head,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,cross,par_head,
      if_true,Nat.add_zero,Nat.sub_zero,Bool.true_and,row,mul]
    rw [Bool.xor_left_comm]
    congr 2
    refine par_congr fun l _ => ?_
    rw [show i+1+(l+1) = i+1+1+l by omega,show t-(l+1) = t-1-l by omega]

theorem cross_congr {k k' : H} {i t : ℕ} {x x' : Tape}
    (hh : ∀ l < t, x l = x' l)
    (hk : ∀ l < t, k (i+1+l,t-1-l) = k' (i+1+l,t-1-l)) :
    cross k i x t = cross k' i x' t :=
  par_congr fun l hl => by rw [hh _ hl,hk _ hl]

theorem mul_right (k : H) : MeasurePreserving (fun h => mul h k) ρ ρ := by
  refine pmp_tri (mul_ct.comp (continuous_id.prodMk continuous_const)).measurable fun s hs => ?_
  obtain ⟨p,hp,hmax⟩ := s.exists_max_image Prod.snd hs
  refine ⟨p,hp,p,fun h q hq => ?_⟩
  have he : cross k q.1 (row q.1 (plus (singleton p) h)) q.2 =
      cross k q.1 (row q.1 h) q.2 := by
    apply cross_congr _ fun _ _ => rfl
    intro l hl
    have hne : (q.1,l) ≠ p := by
      intro e
      have hh : l = p.2 := congrArg Prod.snd e
      have := hmax q hq
      omega
    simp [row,plus,singleton,hne]
  simp only [mul,bend,he]
  by_cases e : q = p <;> simp [row,plus,singleton,e]

theorem mul_left (h : H) : MeasurePreserving (mul h) ρ ρ := by
  refine pmp_tri (mul_ct.comp (continuous_const.prodMk continuous_id)).measurable fun s hs => ?_
  obtain ⟨p,hp,hmax⟩ := s.exists_max_image Prod.snd hs
  refine ⟨p,hp,p,fun k q hq => ?_⟩
  have he : cross (plus (singleton p) k) q.1 (row q.1 h) q.2 =
      cross k q.1 (row q.1 h) q.2 := by
    refine cross_congr (fun _ _ => rfl) ?_
    intro l hl
    have hne : (q.1+1+l,q.2-1-l) ≠ p := by
      intro e
      have hh : q.2-1-l = p.2 := congrArg Prod.snd e
      have := hmax q hq
      omega
    simp [plus,singleton,hne]
  simp only [mul,bend,he]
  by_cases e : q = p <;> simp [plus,singleton,e]

def left (d : Tape) (h : H) : H := fun p =>
  if d p.1 then plus (head (row (p.1+1) h)) (row p.1 h) p.2 else h p

def Sparse (d : Tape) := ∀ i, d i → d (i+1) = false

theorem left_ct (d : Tape) : Continuous (left d) := by
  refine continuous_pi fun ⟨i,t⟩ => ?_
  cases e : d i
  · simp only [left,e,Bool.false_eq_true,if_false]
    exact continuous_apply _
  · simp only [left,e,if_true,plus,row]
    refine bool_ct Bool.xor ?_ (continuous_apply _)
    cases t
    · exact continuous_const
    · simp only [head,Nat.succ_ne_zero,if_false]
      exact continuous_apply _

theorem row_left (d : Tape) (h : H) (i : ℕ) :
    row i (left d h) =
      if d i then plus (head (row (i+1) h)) (row i h) else row i h := by
  funext t
  cases e : d i <;> simp [row,left,e]

theorem left_twice {d : Tape} (hd : Sparse d) (h : H) : left d (left d h) = h := by
  funext p
  rcases p with ⟨i,t⟩
  change row i (left d (left d h)) t = row i h t
  cases e : d i
  · simp [row_left,e]
  · simp [row_left,e,hd i e,plus]

theorem left_mul (d : Tape) (h k : H) :
    left d (mul h k) = mul (left d h) k := by
  funext p
  rcases p with ⟨i,t⟩
  change row i (left d (mul h k)) t = _
  rw [row_left]
  change _ = (k (i,t) ^^ bend k i (row i (left d h)) t)
  cases e : d i
  · simp [e,row_left]
    rfl
  · simp only [e,if_true,row_left,bend_add,bend_head]
    simp only [plus]
    change (_ ^^ (k (i,t) ^^ bend k i (row i h) t)) = _
    rw [Bool.xor_left_comm]

theorem left_pmp {d : Tape} (hd : Sparse d) : MeasurePreserving (left d) ρ ρ := by
  refine pmp_tri (left_ct d).measurable fun s hs => ?_
  obtain ⟨p,hp,hgood⟩ : ∃ p ∈ s, ∀ q ∈ s, d q.1 → q.1+1 ≠ p.1 := by
    by_cases h : ∃ p ∈ s, d p.1 = true
    · obtain ⟨p,hp,h₁⟩ := h
      refine ⟨p,hp,fun q hq h₂ he => ?_⟩
      have hh := hd q.1 h₂
      rw [he,h₁] at hh
      contradiction
    · obtain ⟨p,hp⟩ := hs
      exact ⟨p,hp,fun q hq h₂ => (h ⟨q,hq,h₂⟩).elim⟩
  refine ⟨p,hp,p,fun h q hq => ?_⟩
  unfold left
  cases he : d q.1
  · by_cases eq : q = p <;> simp [plus,singleton,eq]
  · have hem : row (q.1+1) (plus (singleton p) h) = row (q.1+1) h := by
      funext l
      have hn : (q.1+1,l) ≠ p := fun e => hgood q hq he (congrArg Prod.fst e)
      simp [row,plus,singleton,hn]
    rw [hem]
    by_cases eq : q = p <;> simp [plus,singleton,row,eq]

def readKey (u : Affine.U) : H := fun p => u (false,Nat.pair p.1 p.2)

theorem readKey_ct : Continuous readKey := continuous_pi fun _ => continuous_apply _

theorem readKey_pmp : MeasurePreserving readKey Affine.ν ρ := by
  refine pmp_tri readKey_ct.measurable fun s hs => ?_
  obtain ⟨p,hp⟩ := hs
  refine ⟨p,hp,(false,Nat.pair p.1 p.2),fun u q _ => ?_⟩
  rcases p with ⟨i,t⟩
  rcases q with ⟨j,v⟩
  simp only [readKey,plus,singleton,Prod.mk.injEq,Nat.pair_eq_pair,true_and]
  by_cases h : j = i <;> by_cases hv : v = t <;> simp [h,hv]

abbrev X := H × Affine.U
abbrev μ := ρ.prod Affine.ν

def rotate (x : X) : X := (mul x.1 (readKey x.2),x.2)

theorem rotate_ct : Continuous rotate :=
  (mul_ct.comp (continuous_fst.prodMk (readKey_ct.comp continuous_snd))).prodMk continuous_snd

theorem rotate_pmp : MeasurePreserving rotate μ μ := by
  have g : Continuous (Function.uncurry fun u h => mul h (readKey u)) :=
    mul_ct.comp (continuous_snd.prodMk (readKey_ct.comp continuous_fst))
  have p := (MeasurePreserving.id Affine.ν).skew_product g.measurable
    (Eventually.of_forall fun u => (mul_right (readKey u)).map_eq)
  exact Measure.measurePreserving_swap.comp (p.comp Measure.measurePreserving_swap)

def lift {K : ℕ} (i : Affine.Step K) : X → X := Prod.map id (Affine.walk i)
theorem lift_ct {K : ℕ} (i : Affine.Step K) : Continuous (lift i) :=
  continuous_fst.prodMk ((Affine.walk_ct i).comp continuous_snd)

theorem lift_pmp {K : ℕ} (i : Affine.Step K) : MeasurePreserving (lift i) μ μ :=
  (MeasurePreserving.id ρ).prod (Affine.walk_pmp i)

abbrev Branch (K : ℕ) := Affine.Step K × Affine.Step K
def step {K : ℕ} (p : Branch K) := lift p.2 ∘ rotate ∘ lift p.1

theorem step_ct {K : ℕ} (p : Branch K) : Continuous (step p) :=
  (lift_ct _).comp (rotate_ct.comp (lift_ct _))

theorem step_pmp {K : ℕ} (p : Branch K) : MeasurePreserving (step p) μ μ :=
  (lift_pmp _).comp (rotate_pmp.comp (lift_pmp _))

def move (d : Tape) : X → X := Prod.map (left d) id

theorem move_ct (d : Tape) : Continuous (move d) :=
  ((left_ct d).comp continuous_fst).prodMk continuous_snd

theorem move_pmp {d : Tape} (hd : Sparse d) : MeasurePreserving (move d) μ μ :=
  (left_pmp hd).prod (MeasurePreserving.id _)

theorem step_commutes (d : Tape) {K : ℕ} (p : Branch K) (x : X) :
    move d (step p x) = step p (move d x) := by
  simp [move,step,lift,rotate,left_mul]

def corner (N : ℕ) (h k : H) := ∀ i t, i+t < N → h (i,t) = k (i,t)
def sizeU (N : ℕ) := N + 1 + ((Finset.range N).product (Finset.range N)).sup
  (fun p => Nat.pair p.1 p.2)
def narrow (n : ℕ) (u v : Affine.U) := ∀ b i, i < n → u (b,i) = v (b,i)
def same (N : ℕ) (x y : X) := corner N x.1 y.1 ∧ narrow (sizeU N) x.2 y.2

theorem readKey_corner {N : ℕ} {u v : Affine.U} (h : narrow (sizeU N) u v) :
    corner N (readKey u) (readKey v) := by
  intro i t hit
  apply h
  have hm : (i,t) ∈ (Finset.range N).product (Finset.range N) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  have he := Finset.le_sup (f := fun p => Nat.pair p.1 p.2) hm
  unfold sizeU
  simp only at he ⊢
  omega

theorem window {E : Set X} (he : IsClopen E) :
    ∃ N, ∀ M ≥ N, ∀ x y, same M x y → x ∈ E → y ∈ E := by
  let merge : X → Cube (Pos ⊕ Affine.Index) := fun x => Sum.elim x.1 x.2
  let split : Cube (Pos ⊕ Affine.Index) → X := fun z => (z ∘ Sum.inl,z ∘ Sum.inr)
  have hc : Continuous split :=
    (continuous_pi (fun _ => continuous_apply _)).prodMk (continuous_pi (fun _ => continuous_apply _))
  obtain ⟨s,hs⟩ := Bits.finite_bits (he.preimage hc)
  let cost : Pos ⊕ Affine.Index → ℕ := Sum.elim (fun p => p.1+p.2) Prod.snd
  refine ⟨s.sup cost + 1,fun M hM x y hxy hx => ?_⟩
  apply hs (merge x) (merge y) _ hx
  intro j hj
  have h := Finset.le_sup (f := cost) hj
  cases j with
  | inl p =>
    change p.1+p.2 ≤ _ at h
    exact hxy.1 p.1 p.2 (by omega)
  | inr p =>
    change p.2 ≤ _ at h
    exact hxy.2 p.1 p.2 (by unfold sizeU; omega)

def Local (f : X → ℝ) := ∃ N, ∀ x y, same N x y → f x = f y
def expect (f : X → ℝ) (x : X) := ∫ u, f (x.1,u) ∂Affine.ν

theorem expect_ct {f : X → ℝ} (hf : Continuous f) : Continuous (expect f) := by
  have h : Continuous (fun h => ∫ u, f (h,u) ∂Affine.ν) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := Affine.ν)
        (f := fun h u => f (h,u)) hf isCompact_univ
  exact h.comp continuous_fst

theorem expect_corner {f : X → ℝ} {N : ℕ} (hf : ∀ x y, same N x y → f x = f y)
    {x y : X} (hc : corner N x.1 y.1) : expect f x = expect f y := by
  unfold expect
  exact integral_congr_ae (Eventually.of_forall fun u =>
    hf (x.1,u) (y.1,u) ⟨hc,fun _ _ _ => rfl⟩)

theorem mul_corner {N : ℕ} {h h' k k' : H} (hh : corner N h h') (hk : corner N k k') :
    corner N (mul h k) (mul h' k') := by
  intro i t hit
  have he : cross k i (row i h) t = cross k' i (row i h') t :=
    cross_congr (fun l hl => hh i l (by omega))
      (fun l hl => hk (i+1+l) (t-1-l) (by omega))
  simp only [row] at he
  simp only [mul,bend,row,he,hh i t hit,hk i t hit]

theorem local_sub {f : X → ℝ} (hf : Local f) :
    Local (fun x => f x - expect f x) := by
  obtain ⟨N,h⟩ := hf
  exact ⟨N,fun x y he => congrArg₂ HSub.hSub (h x y he) (expect_corner h he.1)⟩

theorem local_rot {f : X → ℝ} (hf : Local f) : Local (expect f ∘ rotate) := by
  obtain ⟨N,h⟩ := hf
  exact ⟨N,fun x y he => expect_corner h (mul_corner he.1 (readKey_corner he.2))⟩

theorem fiber_dep {f : X → ℝ} (hf : Local f) (h : H) :
    ∃ s, Bits.depends (fun u => f (h,u)) s := by
  obtain ⟨N,hf⟩ := hf
  refine ⟨Finset.univ.product (Finset.range (sizeU N)),fun u v huv =>
    hf _ _ ⟨fun _ _ _ => rfl,fun b i hi => huv (b,i)
      (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hi⟩)⟩⟩

theorem fiber_ct {f : X → ℝ} (hf : Continuous f) (h : H) :
    Continuous fun u => f (h,u) := hf.comp (continuous_const.prodMk continuous_id)

theorem fibers_ct {f : X → ℝ} (hf : Continuous f) :
    Continuous fun h => energy Affine.ν (fun u => f (h,u)) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := Affine.ν)
      (f := fun h u => f (h,u)^2) (hf.pow 2) isCompact_univ

theorem fibers {f : X → ℝ} (hf : Continuous f) :
    energy μ f = ∫ h, energy Affine.ν (fun u => f (h,u)) ∂ρ :=
  integral_prod _ (compact_int (hf.pow 2))

theorem project {f : X → ℝ} (hf : Continuous f) :
    energy μ (fun x => f x - expect f x) + energy μ (expect f) = energy μ f := by
  have hc := expect_ct hf
  rw [fibers (hf.sub hc),fibers hc,fibers hf,
    ← integral_add (compact_int (fibers_ct (hf.sub hc))) (compact_int (fibers_ct hc))]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  let m := ∫ u, f (h,u) ∂Affine.ν
  have h0 := fiber_ct hf h
  change (∫ u, (f (h,u) - m)^2 ∂Affine.ν) + (∫ _ : Affine.U, m^2 ∂Affine.ν) =
    ∫ u, f (h,u)^2 ∂Affine.ν
  have he : ∀ u, (f (h,u) - m)^2 = f (h,u)^2 - 2*m*f (h,u) + m^2 := fun u => by ring
  have hi := compact_int (μ := Affine.ν) (h0.pow 2)
  have hj := (compact_int (μ := Affine.ν) h0).const_mul (2*m)
  simp_rw [he]
  have hk : Integrable (fun u => f (h,u)^2 - 2*m*f (h,u)) Affine.ν := hi.sub hj
  rw [integral_add hk (integrable_const (m^2)),integral_sub hi hj,
      integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  unfold m
  ring

set_option maxHeartbeats 800000 in
theorem fiber_step (K : ℕ) [NeZero K] {f : X → ℝ} (hf : Continuous f) (ha : Local f)
    (hz : ∀ h, (∫ u, f (h,u) ∂Affine.ν) = 0) :
    energy μ (mix (@lift K) f) ≤ 4 * energy μ f / K := by
  have hc := mix_ct (@lift_ct K) hf
  rw [fibers hc,fibers hf,← integral_const_mul,← integral_div]
  refine integral_mono (compact_int (fibers_ct hc))
    (compact_int ((continuous_const.mul (fibers_ct hf)).div_const _)) fun h => ?_
  obtain ⟨s,hs⟩ := fiber_dep ha h
  have eq : (fun u => mix (@lift K) f (h,u)) = mix (@Affine.walk K) (fun u => f (h,u)) := by
    funext u
    simp only [mix,lift,Prod.map_apply,id_eq]
  simp only [eq]
  exact Affine.walk_bound K hs (fiber_ct hf h) (hz h)

theorem step_bound (K : ℕ) [NeZero K] {f : X → ℝ} (hf : Continuous f) (ha : Local f)
    (hz : (∫ x, f x ∂μ) = 0) :
    energy μ (mix (@step K) f) ≤ 8 * energy μ f / K := by
  let d := fun x => f x - expect f x
  let e := expect f
  have hd : Continuous d := hf.sub (expect_ct hf)
  have he : Continuous e := expect_ct hf
  have hd0 : ∀ h, (∫ u, d (h,u) ∂Affine.ν) = 0 := by
    intro h
    simp only [d,expect]
    change (∫ u : Affine.U, f (h,u) - (∫ v, f (h,v) ∂Affine.ν) ∂Affine.ν) = 0
    rw [integral_sub (compact_int (μ := Affine.ν) (fiber_ct hf h)) (integrable_const (∫ v, f (h,v) ∂Affine.ν)),
        integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have he0 : ∀ h, (∫ u, (e ∘ rotate) (h,u) ∂Affine.ν) = 0 := by
    intro h
    let r := fun x => ∫ u, f (x,u) ∂Affine.ν
    have hr : Continuous r := he.comp (continuous_id.prodMk (continuous_const
      (y := fun _ => false)))
    have hp := (mul_left h).comp readKey_pmp
    refine (pmp_int hp hr.measurable).trans ?_
    exact (integral_prod f (compact_int hf)).symm.trans hz
  let A := mix (@lift K)
  have hA : Continuous (A d) := mix_ct lift_ct hd
  have hh1 : energy μ (A (A d ∘ rotate)) ≤ 4 * energy μ d / K := by
    apply (energy_mix lift_ct lift_pmp (hA.comp rotate_ct)).trans
    rw [energy_pres rotate_pmp hA.measurable]
    exact fiber_step K hd (local_sub ha) hd0
  have hh2 : energy μ (A (e ∘ rotate)) ≤ 4 * energy μ e / K := by
    have h := fiber_step K (he.comp rotate_ct) (local_rot ha) he0
    rw [energy_pres rotate_pmp he.measurable] at h
    exact h
  have eq : mix (@step K) f = fun x => A (A d ∘ rotate) x + A (e ∘ rotate) x := by
    funext x
    simp only [A,step,mix,avg_prod,Function.comp_apply,← avg_add]
    have er : ∀ (u : X) (j : Affine.Step K), expect f (lift j u) = expect f u := fun _ _ => rfl
    simp only [d,er,avg_sub,avg_const,e,sub_add_cancel]
  rw [eq]
  apply (energy_pair (mix_ct lift_ct (hA.comp rotate_ct))
    (mix_ct lift_ct (he.comp rotate_ct))).trans
  have hm : energy μ d + energy μ e = energy μ f := project hf
  change 2 * (energy μ (A (A d ∘ rotate)) + energy μ (A (e ∘ rotate))) ≤ _
  rw [← hm,mul_add (8:ℝ),add_div]
  rw [mul_div_assoc,mul_div_assoc]
  rw [mul_div_assoc] at hh1 hh2
  linarith

end Matrix

section Gap
variable {X I : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [CompactSpace X] [MetrizableSpace X] [TotallyDisconnectedSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [Fintype I] [Nonempty I]

def fluct (μ : Measure X) (C : Set X) (x : X) :=
  C.indicator (fun _ => (1:ℝ)) x - μ.real C

theorem fluct_ct {C : Set X} (hc : IsClopen C) : Continuous (fluct μ C) :=
  (hc.continuous_indicator continuous_const).sub continuous_const

theorem fluct_zero {C : Set X} (hc : IsClopen C) : (∫ x, fluct μ C x ∂μ) = 0 := by
  have hm := hc.isOpen.measurableSet
  unfold fluct
  rw [integral_sub ((integrable_const _).indicator hm) (integrable_const _),
    integral_indicator_const _ hm,integral_const,smul_eq_mul,mul_one,
    measureReal_univ_eq_one,one_smul,sub_self]

theorem fluct_mass {C : Set X} (hc : IsClopen C) : energy μ (fluct μ C) ≤ μ.real C := by
  have hm := hc.isOpen.measurableSet
  have he : ∀ x, fluct μ C x ^ 2 =
      C.indicator (fun _ => 1 - 2*μ.real C) x + (μ.real C)^2 := by
    intro x
    by_cases h : x ∈ C <;> simp [fluct,h]
    ring
  unfold energy
  simp_rw [he]
  rw [integral_add ((integrable_const _).indicator hm) (integrable_const _),
    integral_indicator_const _ hm,integral_const,smul_eq_mul,measureReal_univ_eq_one,one_smul]
  nlinarith [sq_nonneg (μ.real C)]

theorem large_dev {S : I → X → X} (hs : ∀ i, Continuous (S i))
    {C : Set X} (hc : IsClopen C) (hq : μ.real C ≤ 1/12)
    {r : ℕ} (hr : Fintype.card I = 8*r)
    (hg : energy μ (mix S (fluct μ C)) ≤ μ.real C / 4096) :
    μ.real (many S r C) ≤ μ.real C / 4 := by
  let M := many S r C
  have hm : MeasurableSet M := measurable_many (fun i => (hs i).measurable) _ hc.isOpen.measurableSet
  have bound : M.indicator (fun _ => (1/24 : ℝ)^2) ≤ fun x => mix S (fluct μ C) x ^ 2 := by
    intro x
    by_cases h : x ∈ M
    · rw [Set.indicator_of_mem h]
      refine pow_le_pow_left₀ (by norm_num) ?_ 2
      simp only [mix,fluct,avg_sub,avg_const]
      have hcard : (Fintype.card I : ℝ) = 8*r := by exact_mod_cast hr
      have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
      have ht : (r : ℝ) ≤ (hits S C x).card := by exact_mod_cast (show r ≤ _ from h)
      have hex : avg (fun i => C.indicator (fun _ => (1:ℝ)) (S i x)) =
          (hits S C x).card / (Fintype.card I : ℝ) := by
        simp only [avg,hits,Set.indicator,Finset.sum_boole]
      rw [hex,le_sub_iff_add_le,le_div_iff₀ hp]
      nlinarith
    · rw [Set.indicator_of_notMem h]
      exact sq_nonneg _
  have hh := (integral_mono ((integrable_const _).indicator hm)
    (compact_int ((mix_ct hs (fluct_ct hc)).pow 2)) bound).trans hg
  rw [integral_indicator_const _ hm,smul_eq_mul] at hh
  unfold M at hh
  linarith [measureReal_nonneg (μ := μ) (s := C)]

def Gap (μ : Measure X) (r : ℕ) (S : I → X → X) :=
  ∀ E : Set X, MeasurableSet E → μ.real E ≤ 1/16 → μ.real (many S r E) ≤ μ.real E / 4

theorem gap_extend {S : I → X → X} (hs : ∀ i, MeasurePreserving (S i) μ μ)
    {r : ℕ} (hg : ∀ C, IsClopen C → μ.real C ≤ 1/12 → μ.real (many S r C) ≤ μ.real C / 4) :
    Gap μ r S := by
  intro E he hq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := min (1/48) (ε / ((Fintype.card I : ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hc,hec⟩ := clopen_error (μ := μ) he hd
  have hm := hc.isOpen.measurableSet
  have hdiff := (abs_measureReal_sub_le_measureReal_symmDiff
    he.nullMeasurableSet hm.nullMeasurableSet).trans hec
  have hb : μ.real C ≤ μ.real E + δ := by linarith [(abs_le.mp hdiff).1]
  have hh := hg C hc (by linarith [show δ ≤ 1/48 from min_le_left _ _])
  let A := ⋃ i, S i ⁻¹' symmDiff E C
  have ha : μ.real A ≤ Fintype.card I * δ := by
    apply (measureReal_iUnion_fintype_le _).trans
    have h : ∀ i, μ.real (S i ⁻¹' symmDiff E C) ≤ δ := by
      intro i
      rw [(hs i).measureReal_preimage (he.symmDiff hm).nullMeasurableSet]
      exact hec
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have ht : many S r E ⊆ many S r C ∪ A := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr h
    refine Or.inl (le_trans hx (Finset.card_le_card (show hits S E x ⊆ hits S C x from ?_)))
    intro i hi
    apply mem_hits.mpr
    by_contra hn
    apply h
    exact Set.mem_iUnion.mpr ⟨i,Or.inl ⟨mem_hits.mp hi,hn⟩⟩
  apply ((measureReal_mono ht).trans (measureReal_union_le _ _)).trans
  have heps := (le_div_iff₀ (by positivity : 0 < (Fintype.card I : ℝ)+1)).mp
    (show δ ≤ ε / ((Fintype.card I : ℝ)+1) from min_le_right _ _)
  linarith
end Gap
namespace Matrix

theorem step_gap {K r : ℕ} [NeZero K] (hK : 32768 ≤ K)
    (hr : Fintype.card (Branch K) = 8*r) : Gap μ r (@step K) := by
  refine gap_extend step_pmp fun C hc hq => large_dev step_ct hc hq hr ?_
  have ha : Local (fluct μ C) := by
    obtain ⟨N,hN⟩ := window hc
    refine ⟨N,fun x y he => ?_⟩
    have e : x ∈ C ↔ y ∈ C := ⟨hN N le_rfl x y he,
      hN N le_rfl y x ⟨fun i t h => (he.1 i t h).symm,fun b j h => (he.2 b j h).symm⟩⟩
    simp only [fluct,Set.indicator,e]
  apply (step_bound K (fluct_ct hc) ha (fluct_zero hc)).trans
  have hk : (32768:ℝ) ≤ K := by exact_mod_cast hK
  rw [div_le_iff₀ (by linarith : 0 < (K:ℝ))]
  nlinarith [fluct_mass (μ := μ) hc,mul_le_mul_of_nonneg_left hk
    (show 0 ≤ μ.real C from measureReal_nonneg)]
end Matrix

/-! ## Relations encoding bits of the base oracle -/
namespace Matrix
open MartinArchiveChecks.Effective

abbrev Letter := Bool × Bool × Bool
def stay : Letter := (false,false,false)
def root : Letter := (false,false,true)
def next (n : ℕ) : Letter := (false,true,Effective.sign (n+1))
def test (n : ℕ) (a : Bool) : Letter := (true,Effective.sign (n+1),a)

def colors (b : Tape) (l : Letter) (i : ℕ) :=
  if l.1 then flag (0 < i ∧ Effective.sign i = l.2.1 ∧ ¬ b (i-1) = l.2.2)
  else if l.2.1 then flag (0 < i ∧ Effective.sign i = l.2.2)
  else flag (i = 0 ∧ l.2.2 = true)

def T (b : Tape) (l : Letter) := move (colors b l)
def run (b : Tape) := act (T b)

theorem sparse (b : Tape) (l : Letter) : Sparse (colors b l) := by
  intro i
  have h : Effective.sign i ≠ Effective.sign (i+1) := by
    cases e : Effective.sign (i+1)
    · simp [Effective.sign] at e ⊢
      omega
    · simp [Effective.sign] at e ⊢
      omega
  rcases l with ⟨q,p,t⟩
  cases q <;> cases p <;> simp [colors]
  all_goals intros; solve | omega | exact fun he => h (by simp_all) | simp_all

theorem T_pmp (b : Tape) (l : Letter) : MeasurePreserving (T b l) μ μ :=
  move_pmp (sparse b l)

theorem T_comm (b : Tape) (l : Letter) {K : ℕ} (p : Branch K) (x : X) :
    T b l (step p x) = step p (T b l x) := step_commutes _ _ _

theorem T_stay (b : Tape) : T b stay = id := by
  funext x
  refine Prod.ext (funext fun p => ?_) rfl
  simp [T,move,left,colors,stay]

theorem run_append (b : Tape) (v w : List Letter) (x : X) :
    run b (v ++ w) x = run b w (run b v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons l v ih => exact ih (T b l x)

def line (n : ℕ) (x : X) : Tape := row (n+1) x.1
def basis (n : ℕ) (x : X) : Tape := fun t =>
  if n ≤ t then head (line n x) (t-n) else false

def addTop (u : Tape) (x : X) : X :=
  (fun p => if p.1 = 0 then u p.2 ^^ x.1 p else x.1 p,x.2)

def shift (n : ℕ) (x : X) := addTop (basis n x) x

theorem basis_zero {n t : ℕ} (h : t < n) (x : X) : basis n x t = false := by
  simp [basis,not_le.mpr h]

@[simp] theorem basis_diag (n : ℕ) (x : X) : basis n x n = true := by
  simp [basis,head]

theorem root_eq (b : Tape) : T b root = shift 0 := by
  funext x
  refine Prod.ext (funext fun p => ?_) rfl
  rcases p with ⟨i,t⟩
  cases i <;> simp [T,move,shift,left,colors,root,addTop,basis,line,plus,row]

@[simp] theorem basis_add (n : ℕ) (u : Tape) (x : X) :
    basis n (addTop u x) = basis n x := by
  unfold basis line row addTop
  simp

theorem add_sum (u v : Tape) (x : X) : addTop u (addTop v x) = addTop (plus u v) x := by
  refine Prod.ext (funext fun p => ?_) rfl
  rcases p with ⟨i,t⟩
  cases i <;> simp [addTop,plus,Bool.xor_assoc]

theorem add_comm {d : Tape} (hd : d 0 = false) (v : Tape) (x : X) :
    move d (addTop v x) = addTop v (move d x) := by
  refine Prod.ext (funext fun p => ?_) rfl
  rcases p with ⟨i,t⟩
  unfold move left row addTop
  cases i <;> simp [hd]

theorem next_basis (n : ℕ) (d : Tape) (x : X) :
    plus (basis n x) (basis n (move d x)) =
    if d (n+1) then basis (n+1) x else (fun _ => false) := by
  funext t
  by_cases h : n ≤ t
  · by_cases ht : t = n
    · subst t
      cases e : d (n+1) <;> simp [e,basis_zero (Nat.lt_succ_self _),plus]
    · have he : n+1 ≤ t := by omega
      have hz : t-n ≠ 0 := by omega
      cases e : d (n+1) <;> simp [basis,h,he,head,hz,line,move,row_left,e,plus,
        show t-n-1 = t-(n+1) by omega]
      rw [Bool.xor_left_comm]
      simp
  · have hh : ¬ n+1 ≤ t := by omega
    cases e : d (n+1) <;> simp [e,basis,plus,h,hh]

def bracket (l : Letter) (v : List Letter) := l :: (v ++ l :: v)

theorem bracketing (b : Tape) (l : Letter) (hl : colors b l 0 = false)
    {v : List Letter} {n : ℕ} (hv : run b v = shift n) :
    run b (bracket l v) = if colors b l (n+1) then shift (n+1) else id := by
  funext x
  have ht : T b l (T b l x) = x := Prod.ext (left_twice (sparse b l) x.1) rfl
  have ha : ∀ y u, T b l (addTop u y) = addTop u (T b l y) := fun y u => add_comm hl u y
  change run b (v ++ l :: v) (T b l x) = _
  rw [run_append]
  change run b v (T b l (run b v (T b l x))) = _
  rw [hv]
  unfold shift
  rw [ha,ht,basis_add,add_sum]
  change addTop (plus (basis n x) (basis n (move (colors b l) x))) x = _
  rw [next_basis]
  cases e : colors b l (n+1)
  · simp only [Bool.false_eq_true,if_false,id_eq]
    refine Prod.ext (funext fun p => ?_) rfl
    simp [addTop]
  · rfl

theorem bracketing_id (b : Tape) (l : Letter) {v : List Letter} (hv : run b v = id) :
    run b (bracket l v) = id := by
  funext x
  change run b (v ++ l :: v) (T b l x) = _
  rw [run_append]
  change run b v (T b l (run b v (T b l x))) = _
  rw [hv,id_eq,id_eq]
  exact Prod.ext (left_twice (sparse b l) x.1) rfl

def first (n : ℕ) : List Letter :=
  Nat.rec [root] (fun m w => bracket (next m) w) n
def seek (n : ℕ) (a : Bool) (k : ℕ) : List Letter :=
  Nat.rec (bracket (test n a) (first n)) (fun m w => bracket (next (n+1+m)) w) k
def probe (n : ℕ) (a : Bool) (v : List ℕ) := v.flatMap (seek n a)
def multi (n : ℕ) (v : List ℕ) (x : X) := act (fun k => shift (n+1+k)) v x

theorem first_ok (b : Tape) (n : ℕ) : run b (first n) = shift n := by
  induction n with
  | zero =>
    change run b [root] = _
    exact root_eq b
  | succ n ih =>
    change run b (bracket (next n) (first n)) = _
    rw [bracketing b _ (by simp [colors,next]) ih]
    simp [colors,next]

theorem seek_ok (b : Tape) (n : ℕ) (a : Bool) (k : ℕ) :
    run b (seek n a k) = if b n = a then id else shift (n+1+k) := by
  induction k with
  | zero =>
    change run b (bracket (test n a) (first n)) = _
    rw [bracketing b _ (by simp [colors,test]) (first_ok b n)]
    by_cases e : b n = a <;> simp [colors,test,e]
  | succ k ih =>
    change run b (bracket (next (n+1+k)) (seek n a k)) = _
    by_cases e : b n = a
    · simp only [if_pos e] at ih ⊢
      exact bracketing_id b _ ih
    · simp only [if_neg e] at ih ⊢
      rw [bracketing b _ (by simp [colors,next]) ih]
      simp [colors,next,Nat.add_assoc]

theorem probe_ok (b : Tape) (n : ℕ) (a : Bool) (v : List ℕ) (x : X) :
    run b (probe n a v) x = if b n = a then x else multi n v x := by
  induction v generalizing x with
  | nil =>
    by_cases e : b n = a <;> simp [probe,run,multi,act,e]
  | cons k v ih =>
    change run b (seek n a k ++ probe n a v) x = _
    rw [run_append,seek_ok,ih]
    by_cases e : b n = a <;> simp [e,multi,act]

@[fun_prop] theorem next_pr : Primrec next := by unfold next Effective.sign; fun_prop
@[fun_prop] theorem test_pr : Primrec fun p : ℕ × Bool => test p.1 p.2 := by
  unfold test Effective.sign
  fun_prop
@[fun_prop] theorem bracket_pr {A : Type} [Primcodable A] {l : A → Letter}
    {w : A → List Letter} (hl : Primrec l) (hw : Primrec w) :
    Primrec fun x => bracket (l x) (w x) := by unfold bracket; fun_prop

@[fun_prop] theorem first_pr : Primrec first := by
  exact Primrec.nat_rec₁ (f := fun m w => bracket (next m) w) _
    (.mk (by fun_prop))

theorem seek_pr : Primrec fun p : (ℕ × Bool) × ℕ => seek p.1.1 p.1.2 p.2 := by
  refine Primrec.nat_rec' (α := (ℕ × Bool) × ℕ) (β := List Letter) (h := fun p q => bracket (next (p.1.1+1+q.1)) q.2)
      (g := fun p => bracket (test p.1.1 p.1.2) (first p.1.1)) (f := Prod.snd) ?_ ?_ ?_
  · exact Primrec.snd
  · exact bracket_pr (test_pr.comp Primrec.fst) (first_pr.comp (by fun_prop))
  · exact .mk (by fun_prop)

abbrev Task := (ℕ × Bool) × List ℕ
def program (p : Task) := probe p.1.1 p.1.2 p.2

theorem program_pr : Primrec program := by
  apply pflat (f := @Prod.snd (ℕ × Bool) (List ℕ)) (g := fun p => seek p.1.1 p.1.2)
    Primrec.snd
  exact seek_pr.comp (g := fun p : Task × ℕ => (p.1.1,p.2)) (by fun_prop)
end Matrix

/-! ## Variable branching and an arbitrarily small exceptional set -/
namespace Vote
variable {X I L : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Fintype I] {r : ℕ} {δ : ℝ}

def reject (r : ℕ) (T : L → X → X) (S : I → X → X) (U : Set X) : List L → Set X
  | [] => ∅
  | s :: w => U ∪ (act T (s :: w) ⁻¹' U) ∪ (T s ⁻¹' many S (4*r) (reject r T S U w))
variable {T : L → X → X} {S : I → X → X} {U : Set X}

theorem reject_mass (ht : ∀ s, MeasurePreserving (T s) μ μ)
    (hs : ∀ i, Measurable (S i)) (hx : Gap μ r S)
    (hu : MeasurableSet U) (hμ : μ.real U ≤ δ) (hδ : 0 < δ) (hsδ : δ ≤ 1/64) (w : List L) :
    MeasurableSet (reject r T S U w) ∧ μ.real (reject r T S U w) ≤ 4 * δ := by
  induction w with
  | nil => simp [reject]; positivity
  | cons s w ih =>
    have hp := preserves_act ht (s :: w)
    have hl := measurable_many hs (4*r) ih.1
    rw [reject]
    refine ⟨(hu.union (hu.preimage hp.measurable)).union (hl.preimage (ht s).measurable), ?_⟩
    apply (measureReal_union_le _ _).trans
    rw [(ht s).measureReal_preimage hl.nullMeasurableSet]
    have hr : μ.real (many S (4*r) (reject r T S U w)) ≤ μ.real (reject r T S U w) / 4 :=
      (measureReal_mono (many_mono (by omega : r ≤ (4*r)) (Subset.refl _))).trans
        (hx _ ih.1 (ih.2.trans (by linarith)))
    have hq := measureReal_union_le (μ := μ) U (act T (s :: w) ⁻¹' U)
    rw [hp.measureReal_preimage hu.nullMeasurableSet] at hq
    linarith [ih.2]

def spillAt (r : ℕ) (S : I → X → X) (U : Set X) : ℕ → Set X
  | 0 => U
  | n+1 => U ∪ many S r (spillAt r S U n)

def shieldAt (r : ℕ) (S : I → X → X) (U : Set X) := ⋃ n, spillAt r S U n

theorem spillAt_mono : Monotone (spillAt r S U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact Set.subset_union_left
  | succ n ih =>
    exact Set.union_subset_union (Subset.refl U) (many_mono (le_refl r) ih)

theorem few {x : X} (h : x ∉ shieldAt r S U) :
    (hits S (shieldAt r S U) x).card < r := by
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (many_union spillAt_mono r
    (show x ∈ many S r (⋃ n, spillAt r S U n) from hm))
  exact h (Set.mem_iUnion.mpr ⟨n+1,Or.inr hn⟩)

theorem spill_bound (hs : ∀ i, Measurable (S i)) (hx : Gap μ r S)
    (hu : MeasurableSet U) (hμ : μ.real U ≤ δ) (hδ : 0 < δ) (hsδ : δ ≤ 1/64) :
    MeasurableSet (shieldAt r S U) ∧ μ.real (shieldAt r S U) ≤ 4*δ/3 := by
  have h : ∀ n, MeasurableSet (spillAt r S U n) ∧ μ.real (spillAt r S U n) ≤ 4*δ/3 := by
    intro n
    induction n with
    | zero =>
      exact ⟨hu, hμ.trans (by linarith)⟩
    | succ n ih =>
      rw [spillAt]
      refine ⟨hu.union (measurable_many hs r ih.1), (measureReal_union_le _ _).trans ?_⟩
      have hc := hx _ ih.1 (ih.2.trans (by linarith))
      linarith [ih.2]
  exact ⟨MeasurableSet.iUnion (fun i => (h i).1), le_of_tendsto (increasing_limit spillAt_mono)
    (Eventually.of_forall (fun i => (h i).2))⟩
def trim (r : ℕ) (T : L → X → X) (S : I → X → X) (U : Set X) (w : List L) : Set X :=
  reject r T S U w ∩ ((shieldAt r S U)ᶜ ∩ (act T w ⁻¹' (shieldAt r S U)ᶜ))

theorem trim_reject {e : L} (he : T e = id)
    (hc : ∀ s i x, T s (S i x) = S i (T s x)) (w : List L) :
    trim r T S U (e :: w) ⊆ many S r (trim r T S U w) := by
  intro x hx
  have hu : U ⊆ shieldAt r S U := Set.subset_iUnion (spillAt r S U) 0
  rcases hx with ⟨ha, hx, hy⟩
  change x ∉ shieldAt r S U at hx
  change act T w (T e x) ∉ shieldAt r S U at hy
  rw [he, id_eq] at hy
  have hb : (4*r) ≤ (hits S (reject r T S U w) x).card := by
    rw [reject] at ha
    rcases ha with (h | h) | h
    · exact (hx (hu h)).elim
    · change act T w (T e x) ∈ U at h
      rw [he, id_eq] at h
      exact (hy (hu h)).elim
    · rw [he] at h
      exact h
  have hh : hits S (reject r T S U w) x ⊆
      (hits S (shieldAt r S U) x ∪ hits S (shieldAt r S U) (act T w x)) ∪
        hits S (trim r T S U w) x := by
    intro i hi
    simp only [Finset.mem_union, mem_hits, trim, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage, act_commutes hc] at hi ⊢
    by_cases h : S i x ∈ shieldAt r S U
    · exact Or.inl (Or.inl h)
    by_cases h' : S i (act T w x) ∈ shieldAt r S U
    · exact Or.inl (Or.inr h')
    exact Or.inr ⟨hi,h,h'⟩
  have hq := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  have hr := Finset.card_union_le (hits S (shieldAt r S U) x) (hits S (shieldAt r S U) (act T w x))
  have h1 := few hx
  have h2 := few hy
  change r ≤ (hits S (trim r T S U w) x).card
  omega

/-- One fixed padded prescription, simultaneously for every entry of
an arbitrary sequence of words. The two endpoints alone must be in K. -/
theorem pad_all (ht : ∀ s, MeasurePreserving (T s) μ μ)
    (hs : ∀ i, Measurable (S i))
    (hc : ∀ s i x, T s (S i x) = S i (T s x)) (hx : Gap μ r S)
    (hu : MeasurableSet U) (hμ : μ.real U ≤ δ) (hδ : 0 < δ) (hsδ : δ ≤ 1/64)
    {e : L} (he : T e = id) (words : ℕ → List L) :
    ∃ K : Set X, MeasurableSet K ∧ μ.real Kᶜ < 3*δ ∧
      ∀ j x, x ∈ K → act T (words j) x ∈ K →
        x ∉ reject r T S U (pad e (words j) (j+1)) := by
  obtain ⟨hH,hHμ⟩ := spill_bound hs hx hu hμ hδ hsδ
  have tr : ∀ w, MeasurableSet (trim r T S U w) ∧ μ.real (trim r T S U w) ≤ 4*δ := by
    intro w
    have hf := reject_mass ht hs hx hu hμ hδ hsδ w
    exact ⟨hf.1.inter (hH.compl.inter (hH.compl.preimage (preserves_act ht w).measurable)),
      (measureReal_mono Set.inter_subset_left).trans hf.2⟩
  have decay : ∀ w n, μ.real (trim r T S U (pad e w n)) ≤ 4*δ * (1/4)^n := by
    intro w n
    induction n with
    | zero => simpa only [pow_zero,mul_one,pad] using (tr w).2
    | succ n ih =>
      have hq := tr (pad e w n)
      have hr := hx _ hq.1 (hq.2.trans (by linarith))
      rw [pad, pow_succ]
      apply (measureReal_mono (trim_reject he hc _)).trans
      linarith
  let E := fun j => trim r T S U (pad e (words j) (j+1))
  have hp : ∀ j, μ.real (E j) ≤ δ * (1/4)^j := by
    intro j
    apply (decay (words j) (j+1)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hsum := union_bound hp ((hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_left δ)
  refine ⟨(shieldAt r S U ∪ ⋃ j, E j)ᶜ, (hH.union
    (MeasurableSet.iUnion fun j => (tr _).1)).compl, ?_, ?_⟩
  · rw [compl_compl]
    apply (measureReal_union_le _ _).trans_lt
    apply (add_le_add hHμ hsum).trans_lt
    linarith
  · intro j x hx hy hf
    have h1 : x ∉ shieldAt r S U ∧ x ∉ ⋃ j, E j := not_or.mp hx
    have h2 : act T (words j) x ∉ shieldAt r S U ∧ act T (words j) x ∉ ⋃ j, E j := not_or.mp hy
    apply h1.2
    refine Set.mem_iUnion.mpr ⟨j,hf,h1.1,?_⟩
    change act T (pad e (words j) (j+1)) x ∉ shieldAt r S U
    rw [act_pad he]
    exact h2.1
theorem run_valid {Y : Type} (A : X → Y) (Q : L → I → Y → Y)
    (R : I → Y → Y) (vote : (I → Y) → Y)
    (hv : ∀ (v : I → Y) x (J : Finset I), J.card < (4*r) →
      (∀ i ∉ J, v i = A x) → vote v = A x)
    (hq : ∀ x ∉ U, ∀ s i, Q s i (A x) = A (S i (T s x)))
    (hr : ∀ x ∉ U, ∀ i, R i (A (S i x)) = A x)
    (hc : ∀ s i x, T s (S i x) = S i (T s x)) (w : List L) (x : X)
    (hf : x ∉ reject r T S U w) :
    runWord Q R vote w (A x) = A (act T w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [reject] at hf
    have h1 : x ∉ U := fun h => hf (Or.inl (Or.inl h))
    have h2 : act T w (T s x) ∉ U := fun h => hf (Or.inl (Or.inr h))
    have h3 : (hits S (reject r T S U w) (T s x)).card < (4*r) :=
      Nat.lt_of_not_ge fun h => hf (Or.inr h)
    rw [runWord]
    refine hv _ _ _ h3 ?_
    intro i hi
    change R i (runWord Q R vote w (Q s i (A x))) = A (act T w (T s x))
    rw [hq x h1, ih _ (fun h => hi (mem_hits.mpr h)), act_commutes hc, hr _ h2]

def takeVote (r : ℕ) {I : Type} [Fintype I] (v : I → Stream) : Stream := fun j =>
  if (4*r) < (supporters v j true).card then some true
  else if (4*r) < (supporters v j false).card then some false
  else none

theorem vote_ok {I : Type} [Fintype I] (hi : Fintype.card I = 8*r)
    (v : I → Stream) (z : Tape) (J : Finset I) (hj : J.card < (4*r))
    (hv : ∀ i ∉ J, v i = full z) : takeVote r v = full z := by
  funext j
  have hs : Finset.univ ⊆ supporters v j (z j) ∪ J := by
    intro i _
    by_cases h : i ∈ J
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [hv i h]; rfl⟩)
  have hq := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,hi] at hq
  have hm : (4*r) < (supporters v j (z j)).card := by omega
  cases he : z j with
  | true =>
    rw [he] at hm
    simp [takeVote,full,hm,he]
  | false =>
    rw [he] at hm
    have hs' : supporters v j true ⊆ J := by
      intro i h
      by_contra hn
      have ht := (Finset.mem_filter.mp h).2
      simp [hv i hn,full,he] at ht
    have hl := (Finset.card_le_card hs').trans_lt hj
    simp [takeVote,full,he,hm,not_lt_of_ge hl.le]
theorem pipeline (hI : Fintype.card I = 8*r) {L : Type} {T : L → X → X} {S : I → X → X} {U : Set X}
    (ht : ∀ s, MeasurePreserving (T s) μ μ)
    (hs : ∀ i, Measurable (S i)) (hc : ∀ s i x, T s (S i x) = S i (T s x))
    (hx : Gap μ r S) (hu : MeasurableSet U) (hμ : μ.real U ≤ δ) (hδ : 0 < δ) (hsδ : δ ≤ 1/64)
    {e : L} (he : T e = id) (words : ℕ → List L) (A : X → Tape)
    (Q : L → I → Stream → Stream) (R : I → Stream → Stream)
    (hq : ∀ x ∉ U, ∀ s i, Q s i (full (A x)) = full (A (S i (T s x))))
    (hr : ∀ x ∉ U, ∀ i, R i (full (A (S i x))) = full (A x)) :
    ∃ K : Set X, MeasurableSet K ∧ μ.real Kᶜ < 3*δ ∧
      ∀ j x, x ∈ K → act T (words j) x ∈ K →
        runWord Q R (takeVote r) (pad e (words j) (j+1)) (full (A x)) =
          full (A (act T (words j) x)) := by
  obtain ⟨K,hk,hK,h⟩ := pad_all ht hs hc hx hu hμ hδ hsδ he words
  refine ⟨K,hk,hK,?_⟩
  intro j x hx hy
  have hv := fun v x => vote_ok hI v (A x)
  have u := run_valid (fun y => full (A y)) Q R (takeVote r) hv hq hr hc _ x (h j x hx hy)
  rw [act_pad he] at u
  exact u

open MartinArchiveChecks.Effective Nat.Partrec
theorem vote_iff (hI : Fintype.card I = 8*r) (v : I → Stream) (a : Atom) :
    takeVote r v a.1 = some a.2 ↔ (4*r) < (supporters v a.1 a.2).card := by
  have disj : Disjoint (supporters v a.1 true) (supporters v a.1 false) := by
    rw [Finset.disjoint_left]
    intro i ht hf
    have h := (Finset.mem_filter.mp ht).2.symm.trans (Finset.mem_filter.mp hf).2
    exact (by decide : true ≠ false) (Option.some.inj h)
  have le : (supporters v a.1 true).card + (supporters v a.1 false).card ≤ 8*r := by
    rw [← Finset.card_union_of_disjoint disj]
    exact (Finset.card_le_univ _).trans (le_of_eq hI)
  cases h : a.2 with
  | true =>
    by_cases ht : (4*r) < (supporters v a.1 true).card
    · simp [takeVote,ht]
    · simp [takeVote,ht]
  | false =>
    by_cases hf : (4*r) < (supporters v a.1 false).card
    · have ht : ¬(4*r) < (supporters v a.1 true).card := by omega
      simp [takeVote,hf,ht]
    · simp [takeVote,hf]

theorem compiler (hI : Fintype.card I = 8*r) {Q R : I → O → O}
    (hq : ∀ i, effective (Q i)) (hr : ∀ i, effective (R i)) :
    ∃ w : Code → Code, Primrec w ∧ ∀ c F, represents c F →
      represents (w c) (fun z => takeVote r (fun i => R i (F (Q i z)))) := by
  choose dep h h' using fun i => compile_branch (hq i) (hr i)
  obtain ⟨w,hw,hc⟩ := (Positive.threshold (4*r) h).compile
  refine ⟨w,hw,?_⟩
  intro c F hf a z
  rw [hc, vote_iff hI]
  simp only [fun i => h' i c F hf, supporters]

theorem finite_case {A B C : Type} [Primcodable A] [Fintype A] [Primcodable B]
    [Primcodable C] [Inhabited C] {f : A → B → C} (hf : ∀ a, Primrec (f a)) :
    Primrec (fun p : A × B => f p.1 p.2) := by
  have h : ∀ s : Finset A, ∃ g : A × B → C, Primrec g ∧ ∀ a ∈ s, ∀ b, g (a,b) = f a b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => default,Primrec.const _,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,hg,he⟩ := ih
      refine ⟨fun p => select (p.1 = i) (f i p.2) (g p),
        pselect (Check.eq Primrec.fst (Primrec.const _)) ((hf i).comp Primrec.snd) hg,?_⟩
      intro a ha b
      by_cases h : a = i
      · subst a
        simp
      · simp [h,he a ((Finset.mem_insert.mp ha).resolve_left h)]
  obtain ⟨g,hg,he⟩ := h Finset.univ
  exact hg.of_eq (fun p => he _ (Finset.mem_univ _) _)

theorem words {A : Type} [Fintype A] [Primcodable A] (hI : Fintype.card I = 8*r)
    {Q : A → I → O → O} {R : I → O → O}
    (hq : ∀ l i, effective (Q l i)) (hr : ∀ i, effective (R i))
    {w : ℕ → List A} (hw : Primrec w) (e : A) :
    ∃ v : ℕ → Code, Primrec v ∧ ∀ j, represents (v j)
      (runWord Q R (takeVote r) (pad e (w j) (j+1))) := by
  choose advance ha he using fun l => compiler hI (hq l) hr
  obtain ⟨start,hstart⟩ := effective.has_code effective_id
  have hrun : ∀ l : List A, represents (l.foldr advance start)
      (runWord Q R (takeVote r) l) := by
    intro l
    induction l with
    | nil => exact hstart
    | cons i l ih => exact he i _ _ ih
  have hw' : Primrec (fun j => pad e (w j) (j+1)) := by
    have hp : ∀ n j, pad e (w j) n = List.replicate n e ++ w j := by
      intro n j
      induction n with
      | zero => rfl
      | succ n ih => rw [pad,ih,List.replicate_succ,List.cons_append]
    simp_rw [hp]
    fun_prop
  exact ⟨fun j => (pad e (w j) (j+1)).foldr advance start,
    pfold (h := fun _ => advance) hw' (Primrec.const _) ((finite_case ha).comp Primrec.snd),
    fun _ => hrun _⟩
end Vote

/-! ## Effective use of a finite label -/
namespace Tags
open MartinArchiveChecks.Effective
def marked (j : ℕ) (y : Tape) := Effective.join (fun i => flag (i = j)) y

theorem marked_red (j : ℕ) (y : Tape) : reducible (marked j y) y := by
  refine reducible.merge ?_ (.refl _)
  refine reduction_of_search (p := fun a z => flag (a.1 = j) = a.2) (pos_check ?_)
    (fun _ _ => Iff.rfl)
  fun_prop

theorem erase_mark (j : ℕ) (y : Tape) : reducible y (marked j y) := right_join _ _

def bare (z : O) : O := fun n => z (2*n+1)
theorem bare_eff : effective bare :=
  (pos_test (u := fun a : Atom => lit (2*a.1+1,a.2)) (by fun_prop)).iff (fun _ _ => yes_lit)

theorem bare_marked (j : ℕ) (y : Tape) : bare (given (marked j y)) = given y := by
  funext n
  simp [bare,given,marked]

def fixed (j e : ℕ) (z : O) : O := fun n =>
  if n % 2 = 0 then some (flag (n/2 = j)) else machines e (bare z) (n/2)

theorem fixed_eff (j e : ℕ) : effective (fixed j e) := by
  have h := effective_comp bare_eff (machines_eff e)
  let t := fun a : Atom => a.1 % 2 = 0
  have ht : Check t := by unfold t; fun_prop
  have hv : Check (fun a : Atom => flag (a.1 / 2 = j) = a.2) := by fun_prop
  have ho := Positive.pre h (f := fun a : Atom => (a.1/2,a.2)) (by fun_prop)
  apply (((pos_check ht).and (pos_check hv)).or ((pos_check ht.neg).and ho)).iff
  intro a z
  by_cases hh : a.1 % 2 = 0 <;> simp [fixed,t,hh]

theorem fixed_eq (j k e : ℕ) {x y : Tape} (h : machines e (given x) = given y) :
    fixed j e (given (marked k x)) = given (marked j y) := by
  funext n
  rw [fixed,bare_marked,h]
  by_cases he : n % 2 = 0 <;> simp [he,given,marked,Effective.join]

def label (m : ℕ) (z : Tape) :=
  ((Finset.range m).filter fun i => z (2*i) = true).sum id

theorem label_marked {j m : ℕ} (hj : j < m) (x : Tape) :
    label m (marked j x) = j := by
  simp [label,marked,Finset.filter_eq',Finset.mem_range,hj]

theorem label_local (m : ℕ) :
    localOn ((Finset.range m).image (fun i => 2*i)) (label m) := by
  intro x y h
  have he : ∀ i ∈ Finset.range m, x (2*i) = y (2*i) :=
    fun i hi => h (2*i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  unfold label
  exact congrArg (fun s : Finset ℕ => s.sum id) (Finset.filter_congr (fun i hi => by rw [he i hi]))

theorem build {X : Type} {m : ℕ} (a : X → Fin m) (t : X → ℕ) (j : X → ℕ)
    (h : ∀ x y, a x = a y → t x = t y ∧ j x = j y) :
    ∃ F : O → O, effective F ∧ ∀ p : X, ∀ x y,
      machines (j p) (given x) = given y →
      F (given (marked (a p) x)) = given (marked (t p) y) := by
  have hf : Function.FactorsThrough (fun x => (t x,j x)) (fun x => (a x).val) := by
    intro p q he
    exact Prod.ext (h p q (Fin.ext he)).1 (h p q (Fin.ext he)).2
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff _).mp hf
  let f := fun k => fixed (g k).1 (g k).2
  refine ⟨_,finite_select (label_local m) (g := f) (fun _ => fixed_eff _ _),?_⟩
  intro p x y he
  have hgp : (t p,j p) = g (a p).val := congrFun hg p
  rw [selectMachine,readAt_given,label_marked (a p).isLt]
  simp only [f,← hgp]
  exact fixed_eq _ _ _ he

theorem correct_measurable {X : Type} [MeasurableSpace X] {f g : X → Tape}
    (hf : Measurable f) (hg : Measurable g) (j : ℕ) :
    MeasurableSet {x | machines j (given (f x)) = given (g x)} := by
  have e : {x | machines j (given (f x)) = given (g x)} =
      ⋂ n : ℕ, ⋃ b : Bool, (f ⁻¹' {z | machines j (given z) n = some b}) ∩
        {x | g x n = b} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion,mem_inter_iff,mem_preimage]
    constructor
    · intro h n
      exact ⟨g x n,by rw [h]; rfl,rfl⟩
    · intro h
      funext n
      obtain ⟨b,hb,he⟩ := h n
      rw [hb,← he]
      rfl
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun b =>
    (((positive_open (machines_eff j) (n,b)).measurableSet).preimage hf).inter
      ((measurableSet_singleton b).preimage ((measurable_pi_apply n).comp hg))
end Tags

namespace Matrix
open MartinArchiveChecks.Effective

abbrev Label (N : ℕ) := (Fin N × Fin N → Bool) × (Bool × Fin (sizeU N) → Bool)

def tag0 (N : ℕ) (x : X) : Label N :=
  (fun p => if p.1.val+p.2.val < N then x.1 (p.1,p.2) else false,
    fun p => x.2 (p.1,p.2))

def tag (N : ℕ) (x : X) := Fintype.equivFin (Label N) (tag0 N x)

theorem label_eq {N : ℕ} {x y : X} : tag N x = tag N y ↔ same N x y := by
  rw [tag,tag,Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    constructor
    · intro i t hit
      have he := congrFun (congrArg Prod.fst h) (⟨i,by omega⟩,⟨t,by omega⟩)
      simpa only [tag0,if_pos hit] using he
    · intro b i hi
      exact congrFun (congrArg Prod.snd h) (b,⟨i,hi⟩)
  · intro h
    apply Prod.ext
    · funext p
      simp only [tag0]
      split
      · exact h.1 _ _ (by assumption)
      · rfl
    · exact funext fun p => h.2 _ _ p.2.isLt

theorem move_same {N : ℕ} {x y : X} (d : Tape) (h : same N x y) :
    same N (move d x) (move d y) := by
  refine ⟨?_,h.2⟩
  intro i t hit
  have he : head (row (i+1) x.1) t = head (row (i+1) y.1) t := by
    cases t
    · rfl
    · simp only [head,Nat.succ_ne_zero,if_false]
      exact h.1 _ _ (by omega)
  change left d x.1 (i,t) = left d y.1 (i,t)
  cases e : d i <;> simp only [left,plus,e,if_true,Bool.false_eq_true,
    if_false,he] <;> simp only [row,h.1 i t hit]

theorem mul_reflect {N : ℕ} {h h' k k' : H} (hk : corner N k k')
    (he : corner N (mul h k) (mul h' k')) : corner N h h' := by
  intro i t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hit
    have hc : cross k i (row i h) t = cross k' i (row i h') t :=
      cross_congr (fun l hl => ih l hl (by omega))
        (fun l hl => hk (i+1+l) (t-1-l) (by omega))
    have ha := he i t hit
    simp only [mul,bend,hk i t hit,hc,Bool.xor_right_inj,Bool.xor_left_inj] at ha
    exact ha

theorem rotate_same {N : ℕ} {x y : X} : same N (rotate x) (rotate y) ↔ same N x y :=
  ⟨fun h => ⟨mul_reflect (readKey_corner h.2) h.1,h.2⟩,
    fun h => ⟨mul_corner h.1 (readKey_corner h.2),h.2⟩⟩

theorem narrow_shear {n : ℕ} {u v : Affine.U} (q : Bool) (k : ℕ) :
    narrow n (Affine.shear q k u) (Affine.shear q k v) ↔ narrow n u v := by
  have h : ∀ u v, narrow n u v → narrow n (Affine.shear q k u) (Affine.shear q k v) := by
    intro x y h b i hi
    simp only [Affine.shear,plus,Affine.delay,h b i hi,h (!q) (i-k) (by omega)]
  exact ⟨fun he => by simpa only [Affine.shear_twice] using h _ _ he,h _ _⟩

theorem lift_same {N K : ℕ} {x y : X} (i : Affine.Step K) :
    same N (lift i x) (lift i y) ↔ same N x y := by
  have e : ∀ n u v, narrow n (Affine.slide i.2 u) (Affine.slide i.2 v) ↔ narrow n u v := by
    intro n u v
    simp only [narrow,Affine.slide,plus,Bool.xor_right_inj]
  change (corner N x.1 y.1 ∧ narrow (sizeU N) (Affine.walk i x.2) (Affine.walk i y.2)) ↔ same N x y
  simp only [same,Affine.walk,Function.comp_apply,Affine.pair,Affine.twin,
    e,narrow_shear,id_eq]

theorem step_same {N K : ℕ} {x y : X} (i : Branch K) :
    same N (step i x) (step i y) ↔ same N x y := by
  simp only [step,Function.comp_apply,lift_same,rotate_same]

theorem lookup_window (n : ℕ) {C : ℕ → Set X} (hc : ∀ i, IsClopen (C i)) :
    ∃ N, ∀ x y, same N x y → lookup n C x = lookup n C y := by
  choose b hb using fun i => window (hc i)
  let N := (Finset.range n).sup b
  refine ⟨N,fun x y h => ?_⟩
  have he : (Finset.range n).filter (fun i => x ∈ C i) =
      (Finset.range n).filter (fun i => y ∈ C i) := by
    refine Finset.filter_congr fun i hi => ?_
    have e := hb i N (Finset.le_sup (f := b) hi)
    exact ⟨e x y h,e y x ⟨fun a t h' => (h.1 a t h').symm,fun q j h' => (h.2 q j h').symm⟩⟩
  let g := fun w : Finset ℕ => if hw : w.Nonempty then w.min' hw else 0
  exact congrArg g he

open Tags Nat.Partrec Encodable

abbrev Tuple (K : ℕ) := (Letter → Branch K → ℕ) × (Branch K → ℕ)
def valid {K : ℕ} (b : Tape) (F : X → Tape) (u : Tuple K) : Set X :=
  {x | (∀ l i, machines (u.1 l i) (given (F x)) = given (F (step i (T b l x)))) ∧
       (∀ i, machines (u.2 i) (given (F (step i x))) = given (F x))}

theorem valid_measurable {K : ℕ} (b : Tape) {F : X → Tape} (hf : Measurable F) (u : Tuple K) :
    MeasurableSet (valid b F u) := by
  have h : ∀ l i, Measurable (fun x => F (step i (T b l x))) :=
    fun l (i : Branch K) => hf.comp ((step_ct i).comp (move_ct _)).measurable
  simp only [valid,setOf_and,setOf_forall]
  exact (MeasurableSet.iInter fun l => MeasurableSet.iInter fun i =>
    correct_measurable hf (h l i) _).inter
      (MeasurableSet.iInter fun i => correct_measurable (hf.comp (step_ct i).measurable) hf _)

def Stable {K : ℕ} (b : Tape) (F : X → Tape) :=
  (∀ l x, sameDegree (F x) (F (T b l x))) ∧
  (∀ (i : Branch K) x, sameDegree (F x) (F (step i x)))

theorem valid_cover {K : ℕ} {b : Tape} {F : X → Tape} (hs : Stable (K := K) b F)
    (x : X) : ∃ u : Tuple K, x ∈ valid b F u := by
  choose q hq using fun l i => machines_exist ((hs.1 l x).trans (hs.2 i (T b l x))).2
  choose r hr using fun i => machines_exist (hs.2 i x).1
  exact ⟨(q,r),hq,hr⟩

theorem make_table {K : ℕ} {b : Tape} {F : X → Tape}
    (hf : Measurable F) (hs : Stable (K := K) b F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (D : Set X) (Q : Letter → Branch K → O → O) (R : Branch K → O → O),
      MeasurableSet D ∧ μ.real D ≤ δ ∧ (∀ l i, effective (Q l i)) ∧ (∀ i, effective (R i)) ∧
      (∀ x ∉ D, ∀ l i, Q l i (given (marked (tag N x) (F x))) =
        given (marked (tag N (step i (T b l x))) (F (step i (T b l x))))) ∧
      (∀ x ∉ D, ∀ i, R i (given (marked (tag N (step i x)) (F (step i x)))) =
        given (marked (tag N x) (F x))) := by
  obtain ⟨u,hu⟩ := exists_surjective_nat (Tuple K)
  have h : ∀ x, ∃ j, x ∈ valid b F (u j) := by
    intro x
    obtain ⟨v,hv⟩ := valid_cover hs x
    obtain ⟨i,hi⟩ := hu v
    exact ⟨i,by rwa [hi]⟩
  obtain ⟨n,C,D,hc,hd,he,hv⟩ :=
    finite_lookup (μ := μ) _ (fun i => valid_measurable b hf (u i)) h hδ
  obtain ⟨N,hN⟩ := lookup_window n hc
  let v := fun x => u (lookup n C x)
  have hv' : ∀ x y, same N x y → v x = v y :=
    fun x y h => congrArg u (hN x y h)
  have hq : ∀ (l : Letter) (i : Branch K) (x y : X), tag N x = tag N y →
      (tag N (step i (T b l x))).val = (tag N (step i (T b l y))).val ∧
      (v x).1 l i = (v y).1 l i := by
    intro l i x y h
    have he := label_eq.mp h
    exact ⟨congrArg Fin.val (label_eq.mpr ((step_same i).mpr (move_same _ he))),
      by rw [hv' x y he]⟩
  have hr : ∀ (i : Branch K) (x y : X), tag N (step i x) = tag N (step i y) →
      (tag N x).val = (tag N y).val ∧ (v x).2 i = (v y).2 i := by
    intro i x y h
    have he := (step_same i).mp (label_eq.mp h)
    exact ⟨congrArg Fin.val (label_eq.mpr he),by rw [hv' x y he]⟩
  choose Q hQ hQ' using fun l (i : Branch K) => build (tag N)
    (fun x => (tag N (step i (T b l x))).val) (fun x => (v x).1 l i) (hq l i)
  choose R hR hR' using fun (i : Branch K) => build (fun x => tag N (step i x))
    (fun x => (tag N x).val) (fun x => (v x).2 i) (hr i)
  refine ⟨N,D,Q,R,hd,he,hQ,hR,?_,?_⟩
  · exact fun x hx l i => hQ' l i x _ _ ((hv x hx).1 l i)
  · exact fun x hx i => hR' i x _ _ ((hv x hx).2 i)

def tagged (N : ℕ) (F : X → Tape) (x : X) := marked (tag N x) (F x)

theorem uniform {K r : ℕ} [NeZero K] (hK : 32768 ≤ K)
    (hr : Fintype.card (Branch K) = 8*r)
    {b : Tape} {F : X → Tape} (hf : Measurable F) (hs : Stable (K := K) b F)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/64) :
    ∃ (N : ℕ) (G : Set X) (p : Task → Code), MeasurableSet G ∧ μ.real Gᶜ < 3*δ ∧
      Primrec p ∧ ∀ q x, x ∈ G → run b (program q) x ∈ G → ∀ a : Atom,
      (accepts (p q) a (given (tagged N F x)) ↔ tagged N F (run b (program q) x) a.1 = a.2) := by
  obtain ⟨N,D,Q,R,hd,he,hQ,hR,hQ',hR'⟩ := make_table hf hs hδ
  let w := fun i => program (parse Task i)
  have hw : Primrec w := program_pr.comp (parse_pr Task)
  obtain ⟨p,hp,hcode⟩ := Vote.words hr hQ hR hw stay
  obtain ⟨G,hg,hg',hout⟩ := Vote.pipeline hr (T_pmp b) (fun i => (step_pmp i).measurable)
    (fun l p => T_comm b l p) (step_gap hK hr) hd he hδ hδ' (T_stay b) w (tagged N F) Q R hQ' hR'
  refine ⟨N,G,fun q => p (encode q),hg,hg',hp.comp Primrec.encode,?_⟩
  intro q x hx hy a
  have hwe : w (encode q) = program q := by simp [w,parse_enc]
  have h0 := hout (encode q) x hx (by rw [hwe]; exact hy)
  rw [hwe] at h0
  rw [hcode]
  change runWord Q R (Vote.takeVote r) (pad stay (w (encode q)) (encode q+1))
    (full (tagged N F x)) a.1 = some a.2 ↔ _
  rw [hwe,h0,full,Option.some.injEq]
  rfl

def trapped (G : Set X) (F : X → Tape) (n : ℕ) :=
  {x | ∀ w : List ℕ, multi n w x ∈ G → F x = F (multi n w x)}

theorem multi_ct (n : ℕ) (w : List ℕ) : Continuous (multi n w) := by
  have hc : ∀ v : List Letter, Continuous (run (fun _ => false) v) := by
    intro v
    induction v with
    | nil => exact continuous_id
    | cons l v ih => exact ih.comp (move_ct _)
  have he : multi n w = run (fun _ => false) (probe n true w) := by
    funext x
    simp [probe_ok]
  exact he.symm ▸ hc _

theorem eq_meas {Y : Type} [MeasurableSpace Y] {f g : Y → Tape}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  (isClosed_eq (continuous_fst (X := Tape) (Y := Tape)) continuous_snd).measurableSet.preimage
    (hf.prodMk hg)

theorem trapped_meas {G : Set X} {F : X → Tape} (hg : MeasurableSet G)
    (hf : Measurable F) (n : ℕ) : MeasurableSet (trapped G F n) := by
  have e : trapped G F n = ⋂ w, ((multi n w ⁻¹' G)ᶜ ∪ {x | F x = F (multi n w x)}) := by
    ext x
    simp only [trapped,mem_setOf_eq,mem_iInter,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or]
  rw [e]
  exact MeasurableSet.iInter fun w =>
    (hg.preimage (multi_ct n w).measurable).compl.union
      (eq_meas hf (hf.comp (multi_ct n w).measurable))

abbrev Evidence := List ℕ × ℕ × Bool
def refutes (p : Task → Code) (a : Atom) (z : O) : Prop :=
  ∃ w : Evidence, accepts (p ((a.1,!a.2),w.1)) (w.2.1,!w.2.2) z ∧ z w.2.1 = some w.2.2

theorem refutes_pos {p : Task → Code} (hp : Primrec p) : Positive (refutes p) := by
  have h : Primrec fun t : Atom × Evidence => p ((t.1.1,!t.1.2),t.2.1) := by fun_prop
  have hv := accept_pos h (g := fun t : Atom × Evidence => (t.2.2.1,!t.2.2.2)) (by fun_prop)
  exact (hv.and (Positive.pre effective_id (f := fun t : Atom × Evidence => t.2.2)
    (by fun_prop))).ex

theorem decoding {K r : ℕ} [NeZero K] (hK : 32768 ≤ K)
    (hr : Fintype.card (Branch K) = 8*r)
    {b : Tape} {F : X → Tape} (hf : Measurable F) (hs : Stable (K := K) b F)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/64) :
    ∃ G : Set X, MeasurableSet G ∧ μ.real Gᶜ < 3*δ ∧
      ∀ x ∈ G, ¬reducible b (F x) → ∃ n, x ∈ trapped G F n := by
  obtain ⟨N,G,p,hg,hg',hp,h⟩ := uniform hK hr hf hs hδ hδ'
  refine ⟨G,hg,hg',fun x hx hn => ?_⟩
  by_contra! htr
  apply hn
  refine (marked_red (tag N x) (F x)).trans
    (reduction_of_search (x := tagged N F x) (refutes_pos hp) ?_)
  intro n a
  constructor
  · rintro ⟨⟨v,j,c⟩,hw,he⟩
    by_contra hneq
    have hb : b n = !a := by cases a <;> simp_all
    let q : Task := ((n,!a),v)
    have hid : run b (program q) x = x := by simp [q,program,probe_ok,hb]
    have hd := (h q x hx (hid.symm ▸ hx) (j,!c)).mp hw
    rw [hid] at hd
    have heq : tagged N F x j = c := Option.some.inj he
    simp [heq] at hd
  · intro hb
    have ht := htr n
    simp only [trapped,mem_setOf_eq] at ht
    push_neg at ht
    obtain ⟨v,hv,he⟩ := ht
    obtain ⟨j,hj⟩ : ∃ j, F x j ≠ F (multi n v x) j := by
      by_contra! hall
      exact he (funext hall)
    let q : Task := ((n,!a),v)
    have hid : run b (program q) x = multi n v x := by simp [q,program,probe_ok,hb]
    let c := F x j
    refine ⟨(v,2*j+1,c), (h q x hx (by rwa [hid]) (2*j+1,!c)).mpr ?_,?_⟩
    · rw [hid]
      simp only [tagged,marked,join_odd,c]
      cases h₁ : F x j <;> cases h₂ : F (multi n v x) j <;> simp_all
    · simp [given,tagged,marked,c]
end Matrix

/-! ## Effective inverses of injective maps given by finite tests -/
namespace Tables
open MartinArchiveChecks.Effective

def Operator (f : Tape → Tape) := Tab (fun n x => f x n)

theorem query {f : Tape → Tape} (h : Operator f) : Query fun a : Atom => fun x => f x a.1 = a.2 := by
  have hh : Tab fun a : Atom => fun x => (f x a.1,a.2) :=
    (Tab.pre h Primrec.fst).pair (Tab.pure Primrec.snd)
  exact hh.query (r := fun p => p.1 = p.2) (by fun_prop)

theorem forward {f : Tape → Tape} (h : Operator f) (x : Tape) : reducible (f x) x :=
  (query h).search.reduces fun _ _ => Iff.rfl

theorem compact_clause {f : Tape → Tape} (hf : Continuous f) (hi : Function.Injective f)
    (x : Tape) (n : ℕ) :
    ∃ c : Clause, allYes (given (f x)) c ∧ ∀ y, allYes (given (f y)) c → y n = x n := by
  let B := {y : Tape | y n ≠ x n}
  have hb : IsClosed B :=
    (isClosed_discrete {b | b ≠ x n}).preimage (f := fun y : Tape => y n) (continuous_apply n)
  have hn : f x ∈ (f '' B)ᶜ := by
    rintro ⟨y,hy,e⟩
    exact hy (congrFun (hi e) n)
  have hmem := (hb.isCompact.image hf).isClosed.isOpen_compl.mem_nhds hn
  simp only [nhds_pi,Filter.mem_pi'] at hmem
  obtain ⟨s,U,hu,hsub⟩ := hmem
  refine ⟨s.toList.map (fun i => (i,f x i)),?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rfl
  · intro y hy
    by_contra h
    refine hsub (a := f y) ?_ ⟨y,h,rfl⟩
    intro i hi
    have e : f y i = f x i :=
      Option.some.inj (hy _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩))
    rw [e]
    exact mem_of_mem_nhds (hu i)

theorem backward {f : Tape → Tape} (h : Operator f) (hc : Continuous f)
    (hi : Function.Injective f) (x : Tape) : reducible x (f x) := by
  obtain ⟨t,ht,ht'⟩ := query h
  let valid := fun p : Atom × Clause =>
    incompatible (both (every (p.2.map t)) (negative (lit p.1)))
  have hv : Check valid := by
    unfold valid
    apply incompatible_pr.comp
    fun_prop
  have he : ∀ a c, valid (a,c) ↔ ∀ y, allYes (given (f y)) c → y a.1 = a.2 := by
    intro a c
    simp only [valid,incompatible_iff,yes_both,yes_every,List.forall_mem_map,
      total_negative,yes_lit,given,Option.some.injEq,allYes]
    change (∀ y, ¬((∀ i ∈ c, yes (given y) (t i)) ∧ ¬ y a.1 = a.2)) ↔ _
    simp only [ht',not_and,not_not]
  have hp : Positive fun p : Atom × Clause => fun z => allYes z p.2 := by
    apply (pos_test (u := fun p : Atom × Clause => [p.2]) (by fun_prop)).iff
    intro p z
    simp [yes]
  refine reduction_of_search ((hp.and (pos_check hv)).ex) ?_
  intro n b
  constructor
  · rintro ⟨c,hc,hv⟩
    exact (he _ _).mp hv x hc
  · intro hb
    obtain ⟨c,hh,hu⟩ := compact_clause hc hi x n
    exact ⟨c,hh,(he _ _).mpr (fun y hy => (hu y hy).trans hb)⟩

theorem biject {f : Tape → Tape} (h : Operator f) (hc : Continuous f)
    (hi : Function.Injective f) (x : Tape) : sameDegree x (f x) :=
  ⟨backward h hc hi x, forward h x⟩

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem tab_bin (op : Bool → Bool → Bool) {f g : A → Tape → Bool}
    (hf : Tab f) (hg : Tab g) :
    Tab (fun a x => op (f a x) (g a x)) :=
  hf.map₂ hg (h := fun p => op p.1 p.2) (Primrec.dom_fintype _)

theorem tab_ite {f g : A → Tape → Bool} {p : A → Prop} [DecidablePred p]
    (hp : Check p) (hf : Tab f) (hg : Tab g) :
    Tab (fun a x => if p a then f a x else g a x) := by
  have ht := (Tab.pure (pflag hp)).pair (hf.pair hg)
  apply (ht.map (Primrec.dom_fintype (fun y : Bool × Bool × Bool =>
    if y.1 then y.2.1 else y.2.2))).ofEq
  intro a x
  simp

theorem tab_if {f g d : A → Tape → Bool} (hd : Tab d) (hf : Tab f) (hg : Tab g) :
    Tab (fun a x => if d a x then f a x else g a x) :=
  (hd.pair (hf.pair hg)).map (Primrec.dom_fintype
    (fun y : Bool × Bool × Bool => if y.1 then y.2.1 else y.2.2))

theorem tab_join {f g : Tape → Tape} (hf : Operator f) (hg : Operator g) :
    Operator fun x => Effective.join (f x) (g x) :=
  tab_ite (p := fun n => n%2 = 0) (by fun_prop)
    (Tab.pre hf (f := fun n => n/2) (by fun_prop))
    (Tab.pre hg (f := fun n => n/2) (by fun_prop))

theorem par_fold (f : Tape) (n : ℕ) :
    (List.range n).foldr (fun i b => f i ^^ b) false = Matrix.par f n := by
  have h : ∀ (l : List ℕ) (x : Bool), l.foldr (fun i b => f i ^^ b) x =
      (l.foldr (fun i b => f i ^^ b) false ^^ x) := by
    intro l x
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons,ih,List.foldr_cons,Bool.xor_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,
      Bool.xor_false,h _ (f n),ih,Matrix.par]

theorem tab_par {f : A × ℕ → Tape → Bool} {n : A → ℕ}
    (hf : Tab f) (hn : Primrec n) :
    Tab fun a x => Matrix.par (fun j => f (a,j) x) (n a) :=
  (hf.fold (Primrec.dom_bool₂ Bool.xor) false hn).ofEq fun _ _ => par_fold _ _
end Tables

/-! ## Two computable coordinate systems on a fair tape -/
open MartinArchiveChecks.Effective (join_even join_odd join_split)
abbrev weave := Effective.join
def even (r : Tape) : Tape := fun i => r (2*i)
def odd (r : Tape) : Tape := fun i => r (2*i+1)
abbrev coin := fair ℕ
abbrev twins := coin.prod coin

@[simp] theorem even_weave (x y : Tape) : even (weave x y) = x :=
  funext fun _ => join_even _ _ _
@[simp] theorem odd_weave (x y : Tape) : odd (weave x y) = y :=
  funext fun _ => join_odd _ _ _
@[simp] theorem weave_split (x : Tape) : weave (even x) (odd x) = x := join_split _

theorem weave_ct {Y : Type} [TopologicalSpace Y] {f g : Y → Tape}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun y => weave (f y) (g y)) := by
  refine continuous_pi fun i => ?_
  by_cases h : i%2 = 0
  · simp only [weave,Effective.join,if_pos h]
    exact (continuous_apply _).comp hf
  · simp only [weave,Effective.join,if_neg h]
    exact (continuous_apply _).comp hg

theorem even_ct : Continuous even := continuous_pi fun _ => continuous_apply _
theorem odd_ct : Continuous odd := continuous_pi fun _ => continuous_apply _

theorem weave_add (x y z t : Tape) :
    weave (plus x y) (plus z t) = plus (weave x z) (weave y t) := by
  funext i
  by_cases h : i%2 = 0 <;> simp [weave,Effective.join,plus,h]

theorem pmp_product {I J : Type} [Countable I] [Countable J]
    {f : Cube I × Cube J → Tape} (hc : Continuous f) (hs : Function.Surjective f)
    (ha : ∀ x y, f (plus x.1 y.1,plus x.2 y.2) = plus (f x) (f y)) :
    MeasurePreserving f ((fair I).prod (fair J)) coin := by
  refine pmp_fair hc.measurable fun s h => ?_
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨x,hx⟩ := hs (singleton i)
  refine pmp_cancel ((pmp_plus x.1).prod (pmp_plus x.2)) ((char_ct s).comp hc).measurable ?_
  intro y
  change char s (f (plus x.1 y.1,plus x.2 y.2)) = _
  rw [ha x y,hx,char_flip,if_pos hi]

theorem pmp_reverse {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {μ : Measure X} {ν : Measure Y} (hp : MeasurePreserving f μ ν)
    {g : Y → X} (hm : Measurable g) (hi : ∀ x, g (f x) = x) : MeasurePreserving g ν μ := by
  refine ⟨hm,?_⟩
  rw [← hp.map_eq,Measure.map_map hm hp.measurable,
    show g ∘ f = id from funext hi,Measure.map_id]

theorem weave_pmp : MeasurePreserving (fun p : Tape × Tape => weave p.1 p.2) twins coin :=
  pmp_product (weave_ct continuous_fst continuous_snd)
    (fun x => ⟨(even x,odd x),weave_split x⟩)
    (fun _ _ => weave_add _ _ _ _)

namespace Matrix
def rest (x : X) : Tape :=
  weave (fun i => x.1 ((Nat.unpair i).1+1,(Nat.unpair i).2))
    (weave (fun i => x.2 (false,i)) (fun i => x.2 (true,i)))

def pack (x : X) := weave (row 0 x.1) (rest x)

def push (v w : Tape) : X :=
  (fun p => if p.1 = 0 then v p.2 else even w (Nat.pair (p.1-1) p.2),
   fun p => if p.1 then odd (odd w) p.2 else even (odd w) p.2)

def unpack (r : Tape) := push (even r) (odd r)

theorem pack_ct : Continuous pack := by
  apply weave_ct
  · exact continuous_pi fun _ => (continuous_apply _).comp continuous_fst
  · unfold rest
    apply weave_ct
    · exact continuous_pi fun _ => (continuous_apply _).comp continuous_fst
    · apply weave_ct
      · exact continuous_pi fun _ => (continuous_apply _).comp continuous_snd
      · exact continuous_pi fun _ => (continuous_apply _).comp continuous_snd

theorem push_ct : Continuous (fun p : Tape × Tape => push p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun p => ?_) (continuous_pi fun p => ?_)
  · by_cases h : p.1 = 0
    · simp only [push,if_pos h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [push,if_neg h]
      exact (continuous_apply _).comp continuous_snd
  · cases e : p.1
    · simp only [push,e,Bool.false_eq_true,if_false]
      exact (continuous_apply _).comp (odd_ct.comp continuous_snd)
    · simp only [push,e,if_true]
      exact (continuous_apply _).comp (odd_ct.comp continuous_snd)

theorem unpack_ct : Continuous unpack := push_ct.comp (even_ct.prodMk odd_ct)

@[simp] theorem rest_push (v w : Tape) : rest (push v w) = w := by
  have h : (fun i => (push v w).1 ((Nat.unpair i).1+1,(Nat.unpair i).2)) = even w := by
    funext i
    simp [push]
  unfold rest
  rw [h]
  simp [push]

@[simp] theorem row_push (v w : Tape) : row 0 (push v w).1 = v := rfl

@[simp] theorem pack_push (v w : Tape) : pack (push v w) = weave v w := by
  rw [pack,rest_push,row_push]

@[simp] theorem push_pack (x : X) : push (row 0 x.1) (rest x) = x := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · rcases p with ⟨i,t⟩
    cases i <;> simp [push,rest,row]
  · rcases p with ⟨q,i⟩
    cases q <;> simp [push,rest]

@[simp] theorem unpack_pack (x : X) : unpack (pack x) = x := by
  simp [unpack,pack]
@[simp] theorem pack_unpack (r : Tape) : pack (unpack r) = r := by
  simp [unpack]

theorem pack_pmp : MeasurePreserving pack μ coin := by
  refine pmp_product pack_ct (fun y => ⟨unpack y,pack_unpack y⟩) fun x y => ?_
  have r : rest (plus x.1 y.1,plus x.2 y.2) = plus (rest x) (rest y) := by
    unfold rest
    rw [← weave_add,← weave_add]
    rfl
  rw [pack,r,pack,pack,← weave_add]
  rfl

theorem unpack_pmp : MeasurePreserving unpack coin μ :=
  pmp_reverse pack_pmp unpack_ct.measurable unpack_pack

theorem push_pmp : MeasurePreserving (fun p : Tape × Tape => push p.1 p.2) twins μ := by
  have h : (fun p : Tape × Tape => push p.1 p.2) =
      unpack ∘ fun p : Tape × Tape => weave p.1 p.2 := by
    funext p
    simp [unpack]
  rw [h]
  exact unpack_pmp.comp weave_pmp
end Matrix

namespace Tables
open MartinArchiveChecks.Effective Matrix
structure Reads (x : Tape → X) : Prop where
  h : Tab fun p : Pos => fun z => (x z).1 p
  u : Tab fun p : Affine.Index => fun z => (x z).2 p

theorem pack_reads {x : Tape → X} (hx : Reads x) : Operator (fun z => pack (x z)) := by
  refine tab_join (f := fun z => row 0 (x z).1) (g := fun z => rest (x z)) ?_ ?_
  · exact hx.h.pre (f := fun i => (0,i)) (by fun_prop)
  · unfold rest
    apply tab_join
    · exact hx.h.pre (f := fun i => ((Nat.unpair i).1+1,(Nat.unpair i).2)) (by fun_prop)
    · apply tab_join
      · exact hx.u.pre (f := fun i => (false,i)) (by fun_prop)
      · exact hx.u.pre (f := fun i => (true,i)) (by fun_prop)

theorem even_op {r : Tape → Tape} (h : Operator r) : Operator (fun x => even (r x)) :=
  Tab.pre h (f := fun i => 2*i) (by fun_prop)

theorem odd_op {r : Tape → Tape} (h : Operator r) : Operator (fun x => odd (r x)) :=
  Tab.pre h (f := fun i => 2*i+1) (by fun_prop)

theorem unpack_reads {r : Tape → Tape} (h : Operator r) :
    Reads fun z => unpack (r z) := by
  constructor
  · exact tab_ite (p := fun p : Pos => p.1 = 0) (by fun_prop)
      (Tab.pre (even_op h) Primrec.snd)
      (Tab.pre (even_op (odd_op h)) (f := fun p : Pos => Nat.pair (p.1-1) p.2) (by fun_prop))
  · exact tab_ite (p := fun p : Affine.Index => p.1 = true) (by fun_prop)
      (Tab.pre (odd_op (odd_op (odd_op h))) Primrec.snd)
      (Tab.pre (even_op (odd_op (odd_op h))) Primrec.snd)

theorem colors_tab (l : Letter) {b : Tape → Tape} (hb : Operator b) :
    Tab fun i z => colors (b z) l i := by
  let f := fun p : ℕ × Bool =>
    if l.1 then flag (0 < p.1 ∧ Effective.sign p.1 = l.2.1 ∧ ¬p.2 = l.2.2)
    else if l.2.1 then flag (0 < p.1 ∧ Effective.sign p.1 = l.2.2)
    else flag (p.1 = 0 ∧ l.2.2 = true)
  have hp : Primrec f := by
    cases h : l.1 <;> cases e : l.2.1 <;> simp only [f,h,e,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  exact ((Tab.pure Primrec.id).pair (Tab.pre hb (f := fun i => i-1) (by fun_prop))).map hp

theorem T_reads (l : Letter) {x : Tape → X} (hx : Reads x)
    {b : Tape → Tape} (hb : Operator b) : Reads fun z => T (b z) l (x z) := by
  refine ⟨?_,hx.u⟩
  refine tab_if ((colors_tab l hb).pre Primrec.fst) ?_ hx.h
  refine tab_bin Bool.xor ?_ hx.h
  exact tab_ite (p := fun p : Pos => p.2 = 0) (by fun_prop) (Tab.pure (Primrec.const true))
    (hx.h.pre (f := fun p : Pos => (p.1+1,p.2-1)) (by fun_prop))

theorem rotate_reads {x : Tape → X} (hx : Reads x) : Reads fun z => rotate (x z) := by
  have hk : Tab fun p : Pos => fun z => readKey (x z).2 p :=
    hx.u.pre (f := fun p : Pos => (false,Nat.pair p.1 p.2)) (by fun_prop)
  refine ⟨?_,hx.u⟩
  have ht : Tab (fun p : Pos × ℕ => fun z =>
      (x z).1 (p.1.1,p.2) && readKey (x z).2 (p.1.1+1+p.2,p.1.2-1-p.2)) :=
    tab_bin Bool.and (hx.h.pre (f := fun p : Pos × ℕ => (p.1.1,p.2)) (by fun_prop))
      (hk.pre (f := fun p : Pos × ℕ => (p.1.1+1+p.2,p.1.2-1-p.2)) (by fun_prop))
  exact tab_bin Bool.xor hk (tab_bin Bool.xor hx.h (tab_par ht Primrec.snd))

theorem shear_tab {u : Tape → Affine.U} (q : Bool) (k : ℕ)
    (hu : Tab fun p z => u z p) :
    Tab fun p z => Affine.shear q k (u z) p :=
  tab_bin Bool.xor (tab_ite (p := fun p : Affine.Index => p.1 = q ∧ k ≤ p.2) (by fun_prop)
    (hu.pre (f := fun p : Affine.Index => (!q,p.2-k)) (by fun_prop))
    (Tab.pure (Primrec.const false))) hu

theorem mask_pr {K : ℕ} (m : Affine.Mask K) : Primrec (Affine.mask m) := by
  let v := fun b => (List.range (2*K+1)).map fun i => Affine.mask m (b,i)
  have hv : Primrec v := Primrec.dom_bool _
  have hh : Primrec (fun p : Affine.Index => (v p.1).getD p.2 false) := by fun_prop
  apply hh.of_eq
  intro p
  by_cases he : p.2 < 2*K+1
  · simp [v,List.getD,List.getElem?_map,List.getElem?_range,he]
  · simp [v,List.getD,List.getElem?_map,List.getElem?_range,he,Affine.mask]

theorem lift_reads {K : ℕ} (i : Branch K) {x : Tape → X} (hx : Reads x) :
    Reads fun z => step i (x z) := by
  have hh : ∀ (p : Affine.Step K) (y : Tape → X), Reads y → Reads (fun z => lift p (y z)) := by
    intro p y hy
    refine ⟨hy.h,?_⟩
    exact tab_bin Bool.xor (Tab.pure (mask_pr p.2))
      (shear_tab false (p.1.1.val+1) (shear_tab true (p.1.2.val+1) hy.u))
  exact hh i.2 _ (rotate_reads (hh i.1 _ hx))
end Tables

namespace Tables
open MartinArchiveChecks.Effective Matrix

theorem operator_ct {f : Tape → Tape} (hf : Operator f) : Continuous f := by
  obtain ⟨u,_,h⟩ := query hf
  refine continuous_pi fun n => continuous_def.mpr fun s _ => ?_
  have he : (fun x => f x n) ⁻¹' s = ⋃ b ∈ s, event (u (n,b)) := by
    ext x
    simp [event,h]
  rw [he]
  exact isOpen_iUnion fun b => isOpen_iUnion fun _ => (event_clopen _).isOpen

def actOn (g : Tape → X → X) (z : Tape) :=
  weave (even z) (pack (g (even z) (unpack (odd z))))

theorem act_eq (g : Tape → X → X) (b : Tape) (x : X) :
    actOn g (weave b (pack x)) = weave b (pack (g b x)) := by simp [actOn]

theorem step_inj {K : ℕ} (i : Branch K) : Function.Injective (step i) := by
  intro x y h
  have he : ∀ N, Matrix.same N x y := fun N =>
    (step_same i).mp (label_eq.mp (congrArg (tag N) h))
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · exact (he (p.1+p.2+1)).1 _ _ (Nat.lt_succ_self _)
  · exact (he p.2).2 _ _ (by unfold sizeU; omega)

theorem base_equiv (g : Tape → X → X)
    (hi : ∀ b, Function.Injective (g b))
    (ht : Reads fun z => g (even z) (unpack (odd z)))
    (b : Tape) (x : X) : sameDegree (weave b (pack x)) (weave b (pack (g b x))) := by
  have hob : Operator (@id Tape) := Tab.read Primrec.id
  have ho : Operator (actOn g) := tab_join (even_op hob) (pack_reads ht)
  have hin : Function.Injective (actOn g) := by
    intro v w h
    have he := congrArg even h
    have hd := congrArg odd h
    simp only [actOn,even_weave,odd_weave] at he hd
    rw [he] at hd
    have hu := congrArg unpack hd
    rw [unpack_pack,unpack_pack] at hu
    have h0 := congrArg pack (hi _ hu)
    rw [pack_unpack,pack_unpack] at h0
    exact (weave_split v).symm.trans ((congrArg₂ weave he h0).trans (weave_split w))
  rw [← act_eq]
  exact biject ho (operator_ct ho) hin _

def mirror (z : Tape) := weave (odd z) (even z)
theorem mirror_deg (z : Tape) : sameDegree z (mirror z) := by
  have h : Operator (@id Tape) := Tab.read Primrec.id
  have ho : Operator mirror := tab_join (odd_op h) (even_op h)
  have hi : Function.Involutive mirror := by intro v; simp [mirror]
  exact biject ho (operator_ct ho) hi.injective _

def Invariant (b : Tape) (f : Tape → Tape) :=
  ∀ r s, sameDegree (weave b r) (weave b s) →
    sameDegree (f (weave b r)) (f (weave b s))

theorem stable {b : Tape} {f : Tape → Tape} (hf : Invariant b f) (K : ℕ)
    {F : X → Tape} (he : ∀ x, sameDegree (F x) (f (weave b (pack x)))) :
    Stable (K := K) b F := by
  have hob : Operator (@id Tape) := Tab.read Primrec.id
  have hu := unpack_reads (odd_op hob)
  have h : ∀ g : Tape → X → X, (∀ b, Function.Injective (g b)) →
      (Reads fun z => g (even z) (unpack (odd z))) →
      ∀ x, sameDegree (F x) (F (g b x)) :=
    fun g hi ht x =>
      (he x).trans ((hf _ _ (base_equiv g hi ht b x)).trans (he _).symm)
  constructor
  · intro l
    apply h (fun c => T c l) _ (T_reads l hu (even_op hob))
    intro c
    have hh : Function.Involutive (T c l) :=
      fun x => Prod.ext (left_twice (sparse c l) x.1) rfl
    exact hh.injective
  · intro i
    exact h (fun _ => step i) (fun _ => step_inj i) (lift_reads i hu)

theorem stable_both {b : Tape} {f : Tape → Tape} (hf : Invariant b f) (K : ℕ) :
    Stable (K := K) b (fun x => f (weave b (pack x))) ∧
    Stable (K := K) b (fun x => f (weave b (mirror (pack x)))) :=
  ⟨stable hf K (fun _ => .refl _),
    stable hf K (fun _ => hf _ _ ((sameDegree.refl _).merge (mirror_deg _).symm))⟩

theorem mirror_ct : Continuous mirror := weave_ct odd_ct even_ct
end Tables

/-! ## Two independent axes -/
namespace Axes

theorem ae_exchange {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {p : A → B → Prop}
    (hm : MeasurableSet {a : A × B | p a.1 a.2})
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, p a b) : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, p a b := by
  have h₁ : ∀ᵐ z ∂μ.prod ν, p z.1 z.2 := (Measure.ae_prod_iff_ae_ae hm).mpr h
  have h₂ : ∀ᵐ z ∂ν.prod μ, p z.2 z.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h₁
  exact Measure.ae_ae_of_ae_prod h₂

theorem row_col {E : Set (Tape × Tape)} {F : Tape × Tape → Tape}
    (he : MeasurableSet E) (hf : Measurable F)
    (hr : ∀ v, ∃ c, ∀ᵐ w ∂coin, (v,w) ∈ E → F (v,w) = c)
    (hc : ∀ w, ∃ c, ∀ᵐ v ∂coin, (v,w) ∈ E → F (v,w) = c)
    (hn : ∀ c, ∀ᵐ p ∂twins, F p ≠ c) : ∀ᵐ p ∂twins, p ∉ E := by
  let P := fun (v : Tape) (p : Tape × Tape) => (v,p.1) ∈ E → F (v,p.1) ≠ F p.swap
  have hm : MeasurableSet {z : Tape × (Tape × Tape) | P z.1 z.2} := by
    have h₁ : Measurable (fun z : Tape × (Tape × Tape) => (z.1,z.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    have h₂ : Measurable (fun z : Tape × (Tape × Tape) => z.2.swap) :=
      measurable_swap.comp measurable_snd
    simp only [P,imp_iff_not_or,ne_eq,setOf_or]
    exact (he.preimage h₁).compl.union (Matrix.eq_meas (hf.comp h₁) (hf.comp h₂)).compl
  have h : ∀ᵐ v ∂coin, ∀ᵐ p ∂twins, P v p := by
    refine ae_of_all _ fun v => ?_
    obtain ⟨c,hc⟩ := hr v
    have h₁ : ∀ᵐ p ∂twins, (v,p.1) ∈ E → F (v,p.1) = c :=
      Measure.quasiMeasurePreserving_fst.ae hc
    have h₂ : ∀ᵐ p ∂twins, F p.swap ≠ c :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hn c)
    filter_upwards [h₁,h₂] with p h₁ h₂
    exact fun hp hq => h₂ (hq.symm.trans (h₁ hp))
  have hex := ae_exchange hm h
  have hx : ∀ᵐ p ∂twins, p.swap ∉ E := by
    apply (Measure.ae_prod_iff_ae_ae (he.compl.preimage measurable_swap)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hex] with w hw
    obtain ⟨c,hcw⟩ := hc w
    by_contra hnw
    have hpos : ∃ᵐ v ∂coin, (v,w) ∈ E := hnw
    obtain ⟨v,hv,heq,hv'⟩ := (hpos.and_eventually (hcw.and hw)).exists
    obtain ⟨t,ht,ht',htv⟩ := (hpos.and_eventually (hcw.and hv')).exists
    exact htv ht ((ht' ht).trans (heq hv).symm)
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hx

def combo (g : ℕ → Tape) : List ℕ → Tape
  | [] => fun _ => false
  | i :: w => plus (g i) (combo g w)

theorem combo_append (g : ℕ → Tape) (v w : List ℕ) :
    combo g (v ++ w) = plus (combo g v) (combo g w) := by
  induction v with
  | nil => funext i; simp [combo,plus]
  | cons k v ih =>
    funext i
    simp only [List.cons_append,combo,ih,plus,Bool.xor_assoc]

def Vanish (n : ℕ) (u : Tape) := ∀ i < n, u i = false
def Pivots (N : ℕ) (g : ℕ → Tape) := ∀ j, Vanish (N+j) (g j) ∧ g j (N+j) = true

theorem realize {N : ℕ} {g : ℕ → Tape} (hg : Pivots N g) {u : Tape} (hu : Vanish N u)
    (m : ℕ) : ∃ w, ∀ i < m, combo g w i = u i := by
  induction m with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    by_cases e : m < N
    · exact ⟨[],fun i hi => (hu i (by omega)).symm⟩
    obtain ⟨w,hw⟩ := ih
    by_cases he : combo g w m = u m
    · exact ⟨w,fun i hi => if h : i = m then h.symm ▸ he else hw i (by omega)⟩
    · let j := m - N
      have hj : N+j = m := by unfold j; omega
      refine ⟨j :: w,fun i hi => ?_⟩
      by_cases h : i = m
      · subst i
        have ht : g j m = true := hj ▸ (hg j).2
        simp only [combo,plus,ht]
        cases ee : combo g w m <;> cases eu : u m <;> simp_all
      · have ht : g j i = false := (hg j).1 i (by omega)
        simp [combo,plus,ht,hw i (by omega)]

def orbit (g : ℕ → Tape) (A : Set Tape) :=
  ⋃ w : List ℕ, plus (combo g w) ⁻¹' A

theorem orbit_mem (g : ℕ → Tape) (A : Set Tape) : A ⊆ orbit g A := by
  intro x hx
  have he : plus (combo g []) x = x := funext fun _ => by simp [combo,plus]
  exact Set.mem_iUnion.mpr ⟨[],show plus (combo g []) x ∈ A by rwa [he]⟩

theorem orbit_inv (g : ℕ → Tape) (A : Set Tape) {v : Tape} (h : v ∈ orbit g A)
    (w : List ℕ) : plus (combo g w) v ∈ orbit g A := by
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h
  apply Set.mem_iUnion.mpr
  refine ⟨l ++ w,?_⟩
  have he : plus (combo g (l ++ w)) (plus (combo g w) v) = plus (combo g l) v := by
    funext i
    simp [combo_append,plus,Bool.xor_assoc]
  rw [mem_preimage,he]
  exact hl

theorem vanish_m (N : ℕ) : MeasurableSet {u | Vanish N u} := by
  simp only [Vanish,setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurableSet_singleton false).preimage (measurable_pi_apply i)

theorem translate_ae {N : ℕ} {g : ℕ → Tape} (hg : Pivots N g)
    {B : Set Tape} (hb : MeasurableSet B)
    (hi : ∀ v ∈ B, ∀ w, plus (combo g w) v ∈ B) (u : Tape) (hu : Vanish N u) :
    ∀ᵐ v ∂coin, v ∈ B → plus u v ∈ B := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  obtain ⟨C,hc,hδ⟩ := clopen_error (μ := coin) hb (half_pos hε)
  obtain ⟨s,hs⟩ := Bits.finite_bits hc
  obtain ⟨w,hw⟩ := realize hg hu (s.sup id + 1)
  let a := combo g w
  let D := symmDiff B C
  have hD : MeasurableSet D := hb.symmDiff hc.isOpen.measurableSet
  have ht : {v | ¬(v ∈ B → plus u v ∈ B)} ⊆ (plus a ⁻¹' D) ∪ (plus u ⁻¹' D) := by
    intro v hv
    obtain ⟨hv,hn⟩ := Classical.not_imp.mp hv
    have ha := hi v hv w
    by_cases hC : plus a v ∈ C
    · have hcv : plus u v ∈ C := hs (plus a v) (plus u v) (by
        intro i hi
        have hsi : i < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
        simp [a,plus,hw i hsi]) hC
      exact Or.inr (Or.inr ⟨hcv,hn⟩)
    · exact Or.inl (Or.inl ⟨ha,hC⟩)
  apply ((measureReal_mono ht).trans (measureReal_union_le _ _)).trans
  rw [(pmp_plus a).measureReal_preimage hD.nullMeasurableSet,
      (pmp_plus u).measureReal_preimage hD.nullMeasurableSet]
  unfold D
  linarith

def agree (N : ℕ) (v w : Tape) := ∀ i < N, v i = w i

theorem orbit_ae {N : ℕ} {g : ℕ → Tape} (hg : Pivots N g)
    {A : Set Tape} (ha : MeasurableSet A) :
    ∀ᵐ v ∂coin, ∀ᵐ w ∂coin, v ∈ A → agree N v w → w ∈ orbit g A := by
  let B := orbit g A
  have hb : MeasurableSet B :=
    MeasurableSet.iUnion fun _ => ha.preimage (pmp_plus _).measurable
  have h : ∀ᵐ u ∂coin, ∀ᵐ v ∂coin, Vanish N u → v ∈ B → plus u v ∈ B := by
    refine ae_of_all _ fun u => ?_
    by_cases h : Vanish N u
    · exact (translate_ae hg hb (fun _ => orbit_inv g A) u h).mono fun _ hv _ => hv
    · exact ae_of_all _ fun _ hu => (h hu).elim
  have hm : MeasurableSet {z : Tape × Tape | Vanish N z.1 → z.2 ∈ B → plus z.1 z.2 ∈ B} := by
    simp only [imp_iff_not_or,setOf_or]
    exact ((vanish_m N).preimage measurable_fst).compl.union
      ((hb.preimage measurable_snd).compl.union
      (hb.preimage (plus_ct continuous_fst continuous_snd).measurable))
  filter_upwards [ae_exchange hm h] with v hv
  filter_upwards [(pmp_plus v).quasiMeasurePreserving.ae hv] with w hw
  intro hA he
  have hz : Vanish N (plus v w) := fun i hi => by simp [plus,he i hi]
  have eq : plus (plus v w) v = w := by
    funext i
    simp only [plus]
    rw [Bool.xor_comm,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  exact eq ▸ hw hz (orbit_mem _ _ hA)

theorem same_on_section {N : ℕ} {g : ℕ → Tape} (hg : Pivots N g)
    {A : Set Tape} (ha : MeasurableSet A) {f : Tape → Tape} (hf : Measurable f)
    (hp : ∀ v ∈ A, ∀ w ∈ A, agree N v w)
    (hr : ∀ v ∈ A, ∀ l, plus (combo g l) v ∈ A → f v = f (plus (combo g l) v)) :
    ∃ c, ∀ᵐ v ∂coin, v ∈ A → f v = c := by
  let D := fun (i : ℕ) (b : Bool) => A ∩ {v | f v i = b}
  have hd : ∀ i b, MeasurableSet (D i b) :=
    fun i b => ha.inter ((measurableSet_singleton _).preimage ((measurable_pi_apply i).comp hf))
  have he : ∀ᵐ v ∂coin, ∀ i b, ∀ᵐ w ∂coin,
      v ∈ D i b → agree N v w → w ∈ orbit g (D i b) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun b => orbit_ae hg (hd i b)
  by_cases hn : ∀ᵐ v ∂coin, v ∉ A
  · exact ⟨fun _ => false,hn.mono fun _ hv ha => (hv ha).elim⟩
  have hx : ∃ᵐ v ∂coin, v ∈ A := hn
  obtain ⟨v,hv,hin⟩ := (hx.and_eventually he).exists
  refine ⟨f v,?_⟩
  have hh := ae_all_iff.mpr (fun i => hin i (f v i))
  filter_upwards [hh] with w hw
  intro hwA
  funext i
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (hw i ⟨hv,rfl⟩ (hp v hv w hwA))
  exact (congrFun (hr w hwA l hl.1) i).trans hl.2

open Matrix
def pivots (n : ℕ) (w : Tape) (k : ℕ) := basis (n+1+k) (push (fun _ => false) w)

theorem pivots_ok (n : ℕ) (w : Tape) : Pivots (n+1) (pivots n w) :=
  fun _ => ⟨fun _ hi => basis_zero hi _,basis_diag _ _⟩

theorem basis_push (v w : Tape) (m : ℕ) :
    basis m (push v w) = basis m (push (fun _ => false) w) := by
  unfold basis line row push
  simp

theorem add_push (v w z : Tape) : addTop z (push v w) = push (plus z v) w := by
  refine Prod.ext (funext fun p => ?_) rfl
  rcases p with ⟨i,t⟩
  cases i <;> simp [push,plus,addTop]

theorem multi_push (v w : Tape) (n : ℕ) (l : List ℕ) :
    multi n l (push v w) = push (plus (combo (pivots n w) l) v) w := by
  induction l generalizing v with
  | nil =>
    have he : plus (combo (pivots n w) []) v = v := by funext i; simp [combo,plus]
    rw [he]
    rfl
  | cons k l ih =>
    change multi n l (addTop (basis (n+1+k) (push v w)) (push v w)) = _
    rw [basis_push,add_push,ih]
    refine congrArg (fun u => push u w) ?_
    funext i
    simp only [combo,pivots,plus]
    rw [Bool.xor_assoc,Bool.xor_left_comm]

theorem axis {G : Set X} {F : X → Tape} (n : ℕ) (w : Tape)
    {A : Set Tape} (ha : MeasurableSet A) {f : Tape → Tape} (hf : Measurable f)
    (he : ∀ v, F (push v w) = f v)
    (hg : ∀ v ∈ A, push v w ∈ G ∩ trapped G F n)
    (hp : ∀ v ∈ A, ∀ u ∈ A, agree (n+1) v u) :
    ∃ c, ∀ᵐ v ∂coin, v ∈ A → f v = c := by
  refine same_on_section (pivots_ok n w) ha hf hp ?_
  intro v hv l hl
  have hx := (hg v hv).2 l (by rw [multi_push]; exact (hg _ hl).1)
  rwa [multi_push,he,he] at hx
end Axes

namespace Axes
open Matrix Tables MartinArchiveChecks.Effective

def front (N : ℕ) (v : Tape) (p : Fin N → Bool) := ∀ i : Fin N, v i = p i

def piece (G : Set X) (F : X → Tape) (n : ℕ) (a : Fin (n+1) → Bool) :=
  {p : Tape × Tape | push p.1 p.2 ∈ G ∩ trapped G F n ∧ front (n+1) p.1 a}

theorem piece_meas {G : Set X} {F : X → Tape} (hg : MeasurableSet G) (hf : Measurable F)
    (n : ℕ) (a : Fin (n+1) → Bool) : MeasurableSet (piece G F n a) := by
  have hp := (hg.inter (trapped_meas hg hf n)).preimage push_ct.measurable
  simp only [piece,front,setOf_and,setOf_forall]
  exact hp.inter (MeasurableSet.iInter fun i =>
    (measurableSet_singleton _).preimage ((measurable_pi_apply _).comp measurable_fst))

theorem piece_agree {G : Set X} {F : X → Tape} {n : ℕ} {a : Fin (n+1) → Bool}
    {v v' w : Tape} (h : (v,w) ∈ piece G F n a) (h' : (v',w) ∈ piece G F n a) :
    agree (n+1) v v' :=
  fun i hi => (h.2 ⟨i,hi⟩).trans (h'.2 ⟨i,hi⟩).symm

def orient (Y : Tape × Tape → Tape) (x : X) := Y (row 0 x.1,rest x)
def swap (Y : Tape × Tape → Tape) (p : Tape × Tape) := Y p.swap

theorem orient_ct : Continuous (fun x : X => (row 0 x.1,rest x)) := by
  have he : (fun x : X => (row 0 x.1,rest x)) =
      (fun x : X => (even (pack x),odd (pack x))) := by
    funext x
    simp [pack]
  rw [he]
  exact (even_ct.comp pack_ct).prodMk (odd_ct.comp pack_ct)

theorem piece_null {Y : Tape × Tape → Tape} (hy : Measurable Y)
    (hn : ∀ c, ∀ᵐ p ∂twins, Y p ≠ c)
    {G H : Set X} (hg : MeasurableSet G) (hh : MeasurableSet H)
    (n m : ℕ) (a : Fin (n+1) → Bool) (b : Fin (m+1) → Bool) :
    ∀ᵐ p ∂twins, ¬(p ∈ piece G (orient Y) n a ∧ p.swap ∈ piece H (orient (swap Y)) m b) := by
  have h₁ := piece_meas hg (hy.comp orient_ct.measurable) n a
  have h₂ := piece_meas hh ((hy.comp measurable_swap).comp orient_ct.measurable) m b
  let E := piece G (orient Y) n a ∩ (Prod.swap ⁻¹' piece H (orient (swap Y)) m b)
  have he : MeasurableSet E := h₁.inter (h₂.preimage measurable_swap)
  refine row_col he hy ?_ ?_ hn
  · intro v
    have h : Measurable (fun w : Tape => (v,w)) := measurable_const.prodMk measurable_id
    refine axis (G := H) (F := orient (swap Y)) m v (he.preimage h) (hy.comp h) ?_ ?_ ?_
    · intro w
      simp [orient,swap]
    · exact fun w hw => hw.2.1
    · exact fun _ hw _ hu => piece_agree hw.2 hu.2
  · intro w
    have h : Measurable (fun v : Tape => (v,w)) := measurable_id.prodMk measurable_const
    refine axis (G := G) (F := orient Y) n w (he.preimage h) (hy.comp h) ?_ ?_ ?_
    · intro v
      simp [orient]
    · exact fun v hv => hv.1.1
    · exact fun _ hv _ hu => piece_agree hv.1 hu.1

theorem red_meas {A : Type} [MeasurableSpace A] {Y : A → Tape} (hy : Measurable Y)
    (b : Tape) : MeasurableSet {x | reducible b (Y x)} := by
  have he : {x | reducible b (Y x)} =
      ⋃ j, {x | machines j (given (Y x)) = given b} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    exact ⟨machines_exist,fun ⟨j,hj⟩ => ⟨_,machines_eff j,hj⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => Tags.correct_measurable hy measurable_const j

theorem combine {Y : Tape × Tape → Tape} (hy : Measurable Y)
    (hn : ∀ c, ∀ᵐ p ∂twins, Y p ≠ c)
    {K r : ℕ} [NeZero K] (hK : 32768 ≤ K)
    (hr : Fintype.card (Branch K) = 8*r) {b : Tape}
    (h₁ : Stable (K := K) b (orient Y)) (h₂ : Stable (K := K) b (orient (swap Y))) :
    ∀ᵐ p ∂twins, reducible b (Y p) := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  let δ := min (1/64) (ε/6)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/64 := min_le_left _ _
  obtain ⟨G,hg,hgu,hdg⟩ := decoding hK hr (hy.comp orient_ct.measurable) h₁ hd hd'
  obtain ⟨H,hh,hhu,hdh⟩ := decoding hK hr ((hy.comp measurable_swap).comp orient_ct.measurable)
    h₂ hd hd'
  have h0 : ∀ᵐ p ∂twins, ∀ n m a b, ¬(p ∈ piece G (orient Y) n a ∧
      p.swap ∈ piece H (orient (swap Y)) m b) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ae_all_iff.mpr fun a =>
      ae_all_iff.mpr fun c => piece_null hy hn hg hh n m a c
  let U := (fun p : Tape × Tape => push p.1 p.2) ⁻¹' Gᶜ
  let V := (fun p : Tape × Tape => push p.2 p.1) ⁻¹' Hᶜ
  have ha : ∀ᵐ p ∂twins, ¬reducible b (Y p) → p ∈ U ∪ V := by
    filter_upwards [h0] with p hp
    intro hnr
    by_contra hv
    have hpG : push p.1 p.2 ∈ G := by_contra fun h => hv (Or.inl h)
    have hpH : push p.2 p.1 ∈ H := by_contra fun h => hv (Or.inr h)
    have e : orient Y (push p.1 p.2) = Y p := by simp [orient]
    have e' : orient (swap Y) (push p.2 p.1) = Y p := by simp [orient,swap]
    obtain ⟨n,hg'⟩ := hdg _ hpG (show ¬ reducible b (orient Y (push p.1 p.2)) by rwa [e])
    obtain ⟨m,hh'⟩ := hdh _ hpH
      (show ¬reducible b (orient (swap Y) (push p.2 p.1)) by rwa [e'])
    exact hp n m (fun i => p.1 i) (fun i => p.2 i)
      ⟨⟨⟨hpG,hg'⟩,fun _ => rfl⟩,⟨⟨hpH,hh'⟩,fun _ => rfl⟩⟩
  have u : twins.real U = μ.real Gᶜ :=
    push_pmp.measureReal_preimage hg.compl.nullMeasurableSet
  have v : twins.real V = μ.real Hᶜ :=
    (push_pmp.comp Measure.measurePreserving_swap).measureReal_preimage hh.compl.nullMeasurableSet
  have hle : twins {p | ¬reducible b (Y p)} ≤ twins (U ∪ V) := measure_mono_ae ha
  apply ((ENNReal.toReal_mono (measure_ne_top _ _) hle).trans (measureReal_union_le _ _)).trans
  rw [u,v]
  linarith [show δ ≤ ε/6 from min_le_right _ _]
end Axes

/-! ## The local dichotomy -/
open MartinArchiveChecks.Effective (sameDegree reducible)
open MartinArchiveChecks.Effective.Oracle (degree)
namespace LocalLaw
open Matrix Axes Tables MartinArchiveChecks.Effective

theorem with_size {K : ℕ} [NeZero K] (hK : 32768 ≤ K) (hd : 8 ∣ K)
    {b : Tape} {f : Tape → Tape} (hf : Invariant b f)
    (hm : Measurable (fun z => f (weave b z)))
    (hn : ∀ c, ∀ᵐ z ∂coin, f (weave b z) ≠ c) :
    ∀ᵐ z ∂coin, reducible b (f (weave b z)) := by
  have hw : 8 ∣ Fintype.card (Matrix.Branch K) := by
    simp only [Matrix.Branch,Affine.Step,Fintype.card_prod,Fintype.card_fin]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
  obtain ⟨r,hr⟩ := hw
  let Y := fun p : Tape × Tape => f (weave b (weave p.1 p.2))
  have hy : Measurable Y := hm.comp weave_pmp.measurable
  have hn' : ∀ c, ∀ᵐ p ∂twins, Y p ≠ c :=
    fun c => weave_pmp.quasiMeasurePreserving.ae (hn c)
  have e : orient Y = fun x => f (weave b (pack x)) := rfl
  have e' : orient (Axes.swap Y) = fun x => f (weave b (mirror (pack x))) := by
    funext x
    simp [orient,Y,Axes.swap,mirror,pack]
  have hs := stable_both hf K
  have he := combine hy hn' hK hr (b := b) (by rw [e]; exact hs.1) (by rw [e']; exact hs.2)
  rw [ae_iff]
  change coin {z | reducible b (f (weave b z))}ᶜ = 0
  rw [← weave_pmp.measure_preimage (red_meas hm b).compl.nullMeasurableSet]
  exact ae_iff.mp he

theorem diffuse {b : Tape} {f : Tape → Tape} (hf : Invariant b f)
    (hm : Measurable (fun z => f (weave b z)))
    (hn : ∀ c, ∀ᵐ z ∂coin, f (weave b z) ≠ c) :
    ∀ᵐ z ∂coin, reducible b (f (weave b z)) :=
  with_size (K := 32768) (by decide) (by decide) hf hm hn

theorem finite_shift (l : List ℕ) (x : Tape) :
    sameDegree x (plus (combo singleton l) x) := by
  have ho : Operator (plus (combo singleton l)) := by
    induction l with
    | nil =>
      apply (Tab.read (A := ℕ) Primrec.id).ofEq
      intro n x
      simp [plus,combo]
    | cons i l ih =>
      have h : Primrec (singleton i) := by unfold singleton; fun_prop
      apply (tab_bin Bool.xor (Tab.pure h) ih).ofEq
      intro n x
      simp [plus,combo,Bool.xor_assoc]
  have hi : Function.Involutive (plus (combo singleton l)) := by
    intro y
    funext n
    simp [plus]
  exact biject ho (operator_ct ho) hi.injective x

theorem zero_one {A : Set Tape} (ha : MeasurableSet A)
    (hi : ∀ v w, sameDegree v w → w ∈ A → v ∈ A) (hp : coin A ≠ 0) :
    ∀ᵐ v ∂coin, v ∈ A := by
  have hg : Pivots 0 singleton := by
    intro j
    refine ⟨fun i hi => ?_,?_⟩
    · have hne : i ≠ j := by omega
      simp [singleton,hne]
    · simp [singleton]
  have hx : ∃ᵐ v ∂coin, v ∈ A := frequently_ae_iff.mpr hp
  obtain ⟨v,hv,h⟩ := (hx.and_eventually (orbit_ae hg ha)).exists
  filter_upwards [h] with w hw
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (hw hv (fun _ h => (Nat.not_lt_zero _ h).elim))
  exact hi _ _ (finite_shift l w) hl

theorem eqdeg_meas {A : Type} [MeasurableSpace A] {F G : A → Tape}
    (hf : Measurable F) (hg : Measurable G) :
    MeasurableSet {x | sameDegree (F x) (G x)} := by
  have hm : ∀ f g : A → Tape, Measurable f → Measurable g →
      MeasurableSet {x | reducible (f x) (g x)} := by
    intro f g hf hg
    have he : {x | reducible (f x) (g x)} =
        ⋃ j, {x | machines j (given (g x)) = given (f x)} := by
      ext x
      simp only [mem_setOf_eq,mem_iUnion]
      exact ⟨machines_exist,fun ⟨j,hj⟩ => ⟨_,machines_eff j,hj⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => Tags.correct_measurable hg hf j
  exact (hm F G hf hg).inter (hm G F hg hf)

theorem constant_iff {b : Tape} {f : Tape → Tape} (hf : Invariant b f)
    (hm : Measurable (fun z => f (weave b z))) :
    (∃ c, ∀ᵐ z ∂coin, sameDegree (f (weave b z)) c) ↔
    ∃ c, coin {z | f (weave b z) = c} ≠ 0 := by
  constructor
  · rintro ⟨c,hc⟩
    by_contra! hn
    let out := fun i => fill (machines i (given c))
    have hu : ∀ᵐ z ∂coin, ∀ i, f (weave b z) ≠ out i := by
      apply ae_all_iff.mpr
      intro i
      simpa only [ae_iff,ne_eq,not_not] using hn (out i)
    obtain ⟨z,hz,hz'⟩ := (hc.and hu).exists
    obtain ⟨i,hi⟩ := machines_exist hz.1
    apply hz' i
    rw [show out i = _ from congrArg fill hi]
    rfl
  · rintro ⟨c,hc⟩
    have he : {z | f (weave b z) = c} ⊆ {z | sameDegree (f (weave b z)) c} :=
      fun z hz => show sameDegree _ c by rw [show f (weave b z) = c from hz]; exact .refl _
    refine ⟨c,zero_one (eqdeg_meas hm measurable_const) ?_ (fun h => hc (measure_mono_null he h))⟩
    exact fun v w hvw hw => (hf v w ((sameDegree.refl b).merge hvw)).trans hw
end LocalLaw

theorem local_dichotomy {b : Tape} {f : Tape → Tape}
    (hm : Measurable (fun z => f (weave b z)))
    (hi : ∀ v w, degree (weave b v) = degree (weave b w) →
      degree (f (weave b v)) = degree (f (weave b w))) :
    ((∃ c, ∀ᵐ z ∂coin, degree (f (weave b z)) = degree c) ↔
        ∃ c, coin {z | f (weave b z) = c} ≠ 0) ∧
    ((∃ c, ∀ᵐ z ∂coin, degree (f (weave b z)) = degree c) ∨
        ∀ᵐ z ∂coin, degree b ≤ degree (f (weave b z))) := by
  simp only [Effective.Oracle.eq_iff,Effective.Oracle.le_iff] at hi ⊢
  have he := LocalLaw.constant_iff hi hm
  refine ⟨he,or_iff_not_imp_left.mpr fun h => LocalLaw.diffuse hi hm ?_⟩
  intro c
  have hz : coin {z | f (weave b z) = c} = 0 := by_contra fun hn => h (he.mpr ⟨c,hn⟩)
  simpa only [ae_iff,ne_eq,not_not] using hz

/-- A formulation mentioning only mathlib constants, with the fair law,
characteristic function oracle and join written out. -/
theorem local_martin (b : ℕ → Bool) (f : (ℕ → Bool) → (ℕ → Bool)) :
    let D := fun x : ℕ → Bool =>
      (toAntisymmetrization TuringReducible (fun i => Part.some (x i).toNat) : TuringDegree)
    let μ := Measure.infinitePi (fun _ : ℕ =>
      (PMF.bernoulli (ENNReal.ofReal (1/2)) (by norm_num)).toMeasure)
    let J := fun z : ℕ → Bool => fun i : ℕ =>
      if i%2 = 0 then b (i/2) else z (i/2)
    Measurable (fun z => f (J z)) →
    (∀ v w, D (J v) = D (J w) → D (f (J v)) = D (f (J w))) →
    ((∃ c, ∀ᵐ z ∂μ, D (f (J z)) = D c) ↔ ∃ c, μ {z | f (J z) = c} ≠ 0) ∧
    ((∃ c, ∀ᵐ z ∂μ, D (f (J z)) = D c) ∨ ∀ᵐ z ∂μ, D b ≤ D (f (J z))) := by
  exact fun hm hi => local_dichotomy (b := b) (f := f) hm hi

#print axioms RandomJoin.local_martin

end RandomJoin
