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
# Foundations for the four-permutation theorem

Extracted from the earlier local development SacksPostChecks.lean.
The endpoint proofs, the earlier measure construction and its dichotomy
are omitted. The translation theorem records the bound 8η/3. None of
the definitions or proofs here imports another project besides mathlib.

The four permutations use Grid.step and Grid.exchange. Grid.turn acts
on one row and its complement. Effective.Coordinates realizes these
actions on natural numbers. Bits.Swaps.variance covers deterministic
columns. Library.table and Effective.Address.program_code give a common
translator. BoxProof.brouwer proves the finite fixed point theorem.
Effective.Oracle compares the finite tests and oracle programs with
mathlib's Turing reducibility.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SacksChecks

section SacksChecksPart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem increasing_limit {E : ℕ → Set X} (hm : Monotone E) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋃ n, E n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, E n))).comp
    (tendsto_measure_iUnion_atTop hm)

theorem decreasing_limit {E : ℕ → Set X} (he : ∀ n, MeasurableSet (E n))
    (hm : Antitone E) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋂ n, E n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ n, E n))).comp
    (tendsto_measure_iInter_atTop (fun n => (he n).nullMeasurableSet)
      hm ⟨0, measure_ne_top _ _⟩)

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

/-- No summability condition on missed rounds is needed. -/
theorem infinitely_many {E : ℕ → Set X} {a : ℝ}
    (he : ∀ n, MeasurableSet (E n)) (h : ∀ n, a ≤ μ.real (E n)) :
    a ≤ μ.real {x | ∀ k, ∃ n ≥ k, x ∈ E n} := by
  let P := fun k => ⋃ n ≥ k, E n
  have hm : Antitone P := by
    intro i j hij x hx
    obtain ⟨n,hn,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n,hij.trans hn,hx⟩
  have heq : {x | ∀ k, ∃ n ≥ k, x ∈ E n} = ⋂ k, P k := by
    ext x
    simp only [P, mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [heq]
  apply ge_of_tendsto (decreasing_limit (fun _ => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => he i) hm)
  exact Eventually.of_forall fun k => (h k).trans (measureReal_mono fun x hx =>
    Set.mem_iUnion₂.mpr ⟨k,le_rfl,hx⟩)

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

/-! ## Uniformity by padding (Sections 4 and 5)

The expansion hypothesis is precisely the consequence (6) of the
free group estimate. The set U includes all lookup failures. An
unreliable word has a failed endpoint or at least half its branches
are unreliable. Overcounting failures causes no problem.
-/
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

def fail (T : L → X → X) (S : I → X → X) (U : Set X) : List L → Set X
  | [] => ∅
  | s :: w => U ∪ (act T (s :: w) ⁻¹' U) ∪ (T s ⁻¹' many S 2048 (fail T S U w))

def expand (μ : Measure X) (S : I → X → X) : Prop :=
  ∀ E : Set X, MeasurableSet E → μ.real E ≤ 1/16 → μ.real (many S 512 E) ≤ μ.real E / 4

def η : ℝ := 1/1048576

variable {T : L → X → X} {S : I → X → X} {U : Set X}

theorem fail_mass (ht : ∀ s, MeasurePreserving (T s) μ μ)
    (hs : ∀ i, Measurable (S i)) (hx : expand μ S)
    (hu : MeasurableSet U) (hμ : μ.real U ≤ η) (w : List L) :
    MeasurableSet (fail T S U w) ∧ μ.real (fail T S U w) ≤ 4 * η := by
  induction w with
  | nil => simp [fail, η]
  | cons s w ih =>
    have hp := preserves_act ht (s :: w)
    have hl := measurable_many hs 2048 ih.1
    rw [fail]
    refine ⟨(hu.union (hu.preimage hp.measurable)).union (hl.preimage (ht s).measurable), ?_⟩
    apply (measureReal_union_le _ _).trans
    rw [(ht s).measureReal_preimage hl.nullMeasurableSet]
    have hr : μ.real (many S 2048 (fail T S U w)) ≤ μ.real (fail T S U w) / 4 :=
      (measureReal_mono (many_mono (by decide : 512 ≤ 2048) (Subset.refl _))).trans
        (hx _ ih.1 (ih.2.trans (by norm_num [η])))
    have hq := measureReal_union_le (μ := μ) U (act T (s :: w) ⁻¹' U)
    rw [hp.measureReal_preimage hu.nullMeasurableSet] at hq
    have hη : 0 ≤ η := by norm_num [η]
    linarith [ih.2]

def spill (S : I → X → X) (U : Set X) : ℕ → Set X
  | 0 => U
  | n+1 => U ∪ many S 512 (spill S U n)

def shield (S : I → X → X) (U : Set X) := ⋃ n, spill S U n

theorem spill_mono : Monotone (spill S U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact Set.subset_union_left
  | succ n ih =>
    exact Set.union_subset_union (Subset.refl U) (many_mono (le_refl 512) ih)

theorem shield_few {x : X} (h : x ∉ shield S U) :
    (hits S (shield S U) x).card < 512 := by
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (many_union spill_mono 512
    (show x ∈ many S 512 (⋃ n, spill S U n) from hm))
  exact h (Set.mem_iUnion.mpr ⟨n+1,Or.inr hn⟩)

theorem shield_mass (hs : ∀ i, Measurable (S i)) (hx : expand μ S)
    (hu : MeasurableSet U) (hμ : μ.real U ≤ η) :
    MeasurableSet (shield S U) ∧ μ.real (shield S U) ≤ 4*η/3 := by
  have h : ∀ n, MeasurableSet (spill S U n) ∧ μ.real (spill S U n) ≤ 4*η/3 := by
    intro n
    induction n with
    | zero =>
      exact ⟨hu, hμ.trans (by norm_num [η])⟩
    | succ n ih =>
      rw [spill]
      refine ⟨hu.union (measurable_many hs 512 ih.1), (measureReal_union_le _ _).trans ?_⟩
      have hc := hx _ ih.1 (ih.2.trans (by norm_num [η]))
      linarith [ih.2]
  exact ⟨MeasurableSet.iUnion (fun i => (h i).1), le_of_tendsto (increasing_limit spill_mono)
    (Eventually.of_forall (fun i => (h i).2))⟩

def pad (e : L) (w : List L) : ℕ → List L
  | 0 => w
  | n+1 => e :: pad e w n

theorem act_pad {e : L} (he : T e = id) (w : List L) (n : ℕ) :
    act T (pad e w n) = act T w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad, act, he, ih]

def trimmed (T : L → X → X) (S : I → X → X) (U : Set X) (w : List L) : Set X :=
  fail T S U w ∩ ((shield S U)ᶜ ∩ (act T w ⁻¹' (shield S U)ᶜ))

theorem trim_step {e : L} (he : T e = id)
    (hc : ∀ s i x, T s (S i x) = S i (T s x)) (w : List L) :
    trimmed T S U (e :: w) ⊆ many S 512 (trimmed T S U w) := by
  intro x hx
  have hu : U ⊆ shield S U := Set.subset_iUnion (spill S U) 0
  rcases hx with ⟨ha, hx, hy⟩
  change x ∉ shield S U at hx
  change act T w (T e x) ∉ shield S U at hy
  rw [he, id_eq] at hy
  have hb : 2048 ≤ (hits S (fail T S U w) x).card := by
    rw [fail] at ha
    rcases ha with (h | h) | h
    · exact (hx (hu h)).elim
    · change act T w (T e x) ∈ U at h
      rw [he, id_eq] at h
      exact (hy (hu h)).elim
    · rw [he] at h
      exact h
  have hh : hits S (fail T S U w) x ⊆
      (hits S (shield S U) x ∪ hits S (shield S U) (act T w x)) ∪
        hits S (trimmed T S U w) x := by
    intro i hi
    simp only [Finset.mem_union, mem_hits, trimmed, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage, act_commutes hc] at hi ⊢
    by_cases h : S i x ∈ shield S U
    · exact Or.inl (Or.inl h)
    by_cases h' : S i (act T w x) ∈ shield S U
    · exact Or.inl (Or.inr h')
    exact Or.inr ⟨hi,h,h'⟩
  have hq := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  have hr := Finset.card_union_le (hits S (shield S U) x) (hits S (shield S U) (act T w x))
  have h1 := shield_few hx
  have h2 := shield_few hy
  change 512 ≤ (hits S (trimmed T S U w) x).card
  omega

/-- One fixed padded prescription, simultaneously for every entry of
an arbitrary sequence of words. The two endpoints alone must be in K. -/
theorem uniform_padding (ht : ∀ s, MeasurePreserving (T s) μ μ)
    (hs : ∀ i, Measurable (S i))
    (hc : ∀ s i x, T s (S i x) = S i (T s x)) (hx : expand μ S)
    (hu : MeasurableSet U) (hμ : μ.real U ≤ η)
    {e : L} (he : T e = id) (words : ℕ → List L) :
    ∃ K : Set X, MeasurableSet K ∧ μ.real Kᶜ ≤ 8*η/3 ∧
      ∀ j x, x ∈ K → act T (words j) x ∈ K →
        x ∉ fail T S U (pad e (words j) (j+1)) := by
  obtain ⟨hH,hHμ⟩ := shield_mass hs hx hu hμ
  have tr : ∀ w, MeasurableSet (trimmed T S U w) ∧ μ.real (trimmed T S U w) ≤ 4*η := by
    intro w
    have hf := fail_mass ht hs hx hu hμ w
    exact ⟨hf.1.inter (hH.compl.inter (hH.compl.preimage (preserves_act ht w).measurable)),
      (measureReal_mono Set.inter_subset_left).trans hf.2⟩
  have decay : ∀ w n, μ.real (trimmed T S U (pad e w n)) ≤ 4*η * (1/4)^n := by
    intro w n
    induction n with
    | zero => simpa only [pow_zero,mul_one,pad] using (tr w).2
    | succ n ih =>
      have hq := tr (pad e w n)
      have hr := hx _ hq.1 (hq.2.trans (by norm_num [η]))
      rw [pad, pow_succ]
      apply (measureReal_mono (trim_step he hc _)).trans
      linarith
  let E := fun j => trimmed T S U (pad e (words j) (j+1))
  have hp : ∀ j, μ.real (E j) ≤ η * (1/4)^j := by
    intro j
    apply (decay (words j) (j+1)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hsum := union_bound hp ((hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_left η)
  refine ⟨(shield S U ∪ ⋃ j, E j)ᶜ, (hH.union
    (MeasurableSet.iUnion fun j => (tr _).1)).compl, ?_, ?_⟩
  · rw [compl_compl]
    apply (measureReal_union_le _ _).trans
    apply (add_le_add hHμ hsum).trans
    norm_num [η]
  · intro j x hx hy hf
    have h1 : x ∉ shield S U ∧ x ∉ ⋃ j, E j := not_or.mp hx
    have h2 : act T (words j) x ∉ shield S U ∧ act T (words j) x ∉ ⋃ j, E j := not_or.mp hy
    apply h1.2
    refine Set.mem_iUnion.mpr ⟨j,hf,h1.1,?_⟩
    change act T (pad e (words j) (j+1)) x ∉ shield S U
    rw [act_pad he]
    exact h2.1

/-- Y can be a space of partial answer streams. The only property of vote
used here is correctness when a strict majority give the full true stream. -/
def runWord {Y : Type*} (Q : L → I → Y → Y) (R : I → Y → Y) (vote : (I → Y) → Y) :
    List L → Y → Y
  | [] => id
  | s :: w => fun p => vote fun i => R i (runWord Q R vote w (Q s i p))

theorem run_correct {Y : Type*} (A : X → Y) (Q : L → I → Y → Y)
    (R : I → Y → Y) (vote : (I → Y) → Y)
    (hv : ∀ (v : I → Y) x (J : Finset I), J.card < 2048 →
      (∀ i ∉ J, v i = A x) → vote v = A x)
    (hq : ∀ x ∉ U, ∀ s i, Q s i (A x) = A (S i (T s x)))
    (hr : ∀ x ∉ U, ∀ i, R i (A (S i x)) = A x)
    (hc : ∀ s i x, T s (S i x) = S i (T s x)) (w : List L) (x : X)
    (hf : x ∉ fail T S U w) :
    runWord Q R vote w (A x) = A (act T w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [fail] at hf
    have h1 : x ∉ U := fun h => hf (Or.inl (Or.inl h))
    have h2 : act T w (T s x) ∉ U := fun h => hf (Or.inl (Or.inr h))
    have h3 : (hits S (fail T S U w) (T s x)).card < 2048 :=
      Nat.lt_of_not_ge fun h => hf (Or.inr h)
    rw [runWord]
    refine hv _ _ _ h3 ?_
    intro i hi
    change R i (runWord Q R vote w (Q s i (A x))) = A (act T w (T s x))
    rw [hq x h1, ih _ (fun h => hi (mem_hits.mpr h)), act_commutes hc, hr _ h2]

end Uniformity

end SacksChecksPart

section PrefixPart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-! ## Coverage for the reconstruction argument -/
def successes {d : ℕ} (C : Fin d → Set X) (x : X) : Finset (Fin d) :=
  Finset.univ.filter fun i => x ∈ C i

def covered {d : ℕ} (C : Fin d → Set X) : Set X :=
  {x | 3*d < 4*(successes C x).card}

/-- A finite family with high average probability covers more than three
quarters of the votes on a large set, without independence. -/
theorem coverage {d : ℕ} (hd : 0 < d) {C : Fin d → Set X}
    (hC : ∀ i, MeasurableSet (C i))
    (hav : (97/100 : ℝ) * d ≤ ∑ i, μ.real (C i)) :
    MeasurableSet (covered C) ∧ 88/100 ≤ μ.real (covered C) := by
  let f := fun (i : Fin d) => (C i).indicator (1 : X → ℝ)
  have hf : ∀ i, Integrable (f i) μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (hC i)
  have hg : ∀ x, (∑ i, f i x) = ((successes C x).card : ℝ) := by
    intro x
    simp only [f, successes, Set.indicator, Pi.one_apply, Finset.sum_boole]
  have hc : MeasurableSet (covered C) := by
    have eq : covered C = {x | 3*(d : ℝ) < 4 * ∑ i, f i x} := by
      ext x
      simp only [covered, mem_setOf_eq, hg]
      norm_cast
    rw [eq]
    exact measurableSet_lt measurable_const (measurable_const.mul
      (Finset.measurable_sum _ fun i _ => measurable_const.indicator (hC i)))
  refine ⟨hc, ?_⟩
  have bound : (fun x => ∑ i, f i x) ≤
      fun x => (3*(d : ℝ)/4) + (covered C).indicator (fun _ => (d : ℝ)/4) x := by
    intro x
    simp only [hg]
    by_cases h : x ∈ covered C
    · rw [Set.indicator_of_mem h]
      have hz : (successes C x).card ≤ d := by
        simpa [successes] using Finset.card_filter_le (Finset.univ : Finset (Fin d))
          (fun i => x ∈ C i)
      have hz' : ((successes C x).card : ℝ) ≤ d := by exact_mod_cast hz
      linarith
    · rw [Set.indicator_of_notMem h]
      have hl : 4 * (successes C x).card ≤ 3*d := Nat.le_of_not_gt h
      have hl' : (4:ℝ) * (successes C x).card ≤ 3*d := by exact_mod_cast hl
      linarith
  have h₁ := integrable_const (μ := μ) (3*(d : ℝ)/4)
  have h₂ := (integrable_const (μ := μ) ((d : ℝ)/4)).indicator hc
  have step := integral_mono (integrable_finset_sum _ (fun i _ => hf i)) (h₁.add h₂) bound
  change (∫ x, ∑ i, f i x ∂μ) ≤ ∫ x, 3*(d : ℝ)/4 +
    (covered C).indicator (fun _ => (d : ℝ)/4) x ∂μ at step
  rw [integral_finset_sum _ (fun i _ => hf i), integral_add h₁ h₂, integral_const,
    integral_indicator_const _ hc, measureReal_univ_eq_one, one_smul, smul_eq_mul] at step
  have hh : ∀ i, ∫ x, f i x ∂μ = μ.real (C i) := fun i => integral_indicator_one (hC i)
  simp only [hh] at step
  apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ) by exact_mod_cast hd)
  linarith

abbrev Tape := ℕ → Bool

end PrefixPart

section SamplesPart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-! ## Consequences of the variance estimate (Sections 3 and 5) -/

def freq {d : ℕ} (S : Fin d → X → X) (E : Set X) (x : X) : ℝ :=
  ((hits S E x).card : ℝ) / d

def varianceBound {d : ℕ} (μ : Measure X) (S : Fin d → X → X) : Prop :=
  ∀ E : Set X, MeasurableSet E →
    Integrable (fun x => (freq S E x - μ.real E)^2) μ ∧
    ∫ x, (freq S E x - μ.real E)^2 ∂μ ≤ 4 * μ.real E * (1 - μ.real E) / d

def tail {d : ℕ} (μ : Measure X) (S : Fin d → X → X) (E : Set X) (t : ℝ) :=
  {x | t ≤ |freq S E x - μ.real E|}

theorem meas_freq {d : ℕ} {S : Fin d → X → X} (hs : ∀ i, Measurable (S i))
    {E : Set X} (he : MeasurableSet E) : Measurable (freq S E) := by
  let f := fun (i : Fin d) => (S i ⁻¹' E).indicator (1 : X → ℝ)
  have eq : freq S E = fun x => (∑ i, f i x) / d := by
    ext x
    simp only [freq, hits, f, Set.indicator, Set.mem_preimage, Pi.one_apply, Finset.sum_boole]
  rw [eq]
  exact (Finset.measurable_sum _ (fun i _ =>
    measurable_const.indicator (he.preimage (hs i)))).div_const _

theorem deviation {d : ℕ} {S : Fin d → X → X} (hs : ∀ i, Measurable (S i))
    (hv : varianceBound μ S) {E : Set X} (he : MeasurableSet E) {t : ℝ} (ht : 0 < t) :
    μ.real (tail μ S E t) * t^2 ≤ 4 * μ.real E * (1 - μ.real E) / d := by
  have hm : MeasurableSet (tail μ S E t) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((meas_freq hs he).sub (measurable_const (a := μ.real E))))
  let f := (tail μ S E t).indicator (fun _ => t^2)
  have bound : f ≤ (fun x => (freq S E x - μ.real E)^2) := by
    intro x
    by_cases hx : x ∈ tail μ S E t
    · simp only [f, Set.indicator_of_mem hx]
      exact (pow_le_pow_left₀ ht.le (show t ≤ |freq S E x - μ.real E| from hx) 2).trans
        (le_of_eq (sq_abs _))
    · simp only [f, Set.indicator_of_notMem hx]
      exact sq_nonneg _
  have step := (integral_mono ((integrable_const _).indicator hm) (hv _ he).1 bound).trans
    (hv _ he).2
  rw [integral_indicator_const _ hm,smul_eq_mul] at step
  exact step

theorem variance_expands {d : ℕ} (hd : (d : ℝ) = 4096) {S : Fin d → X → X} (hs : ∀ i, Measurable (S i))
    (hv : varianceBound μ S) : expand μ S := by
  intro E he hq
  have hs' : many S 512 E ⊆ tail μ S E (1/16) := by
    intro x hx
    have hw : (512 : ℝ) ≤ (hits S E x).card :=
      by exact_mod_cast (show 512 ≤ (hits S E x).card from hx)
    apply le_trans _ (le_abs_self (freq S E x - μ.real E))
    unfold freq
    rw [hd]
    linarith
  have hh := deviation hs hv he (by norm_num : (0 : ℝ) < 1/16)
  rw [hd] at hh
  apply (measureReal_mono hs').trans
  nlinarith [sq_nonneg (μ.real E)]

def sizes (d : ℕ → ℕ) : Prop := ∀ n, (d n : ℝ) = 8589934592 * 2^n

end SamplesPart

section LimitPart

abbrev UnitInt := Set.Icc (0 : ℝ) 1
abbrev Cube := ℕ → UnitInt

def finiteBrouwer : Prop :=
  ∀ n : ℕ, ∀ f : (Fin n → UnitInt) → (Fin n → UnitInt), Continuous f → ∃ p, f p = p

theorem cube_fixed (hb : finiteBrouwer) {F : Cube → Cube} (hc : Continuous F) :
    ∃ p, F p = p := by
  have hf : ∀ n : ℕ, ∃ q : Cube, ∀ i, i < n → F q i = q i := by
    intro n
    let put := fun (z : Fin n → UnitInt) (i : ℕ) =>
      if h : i < n then z ⟨i,h⟩ else (⟨0, le_rfl, zero_le_one⟩ : UnitInt)
    have hp : Continuous put := by
      apply continuous_pi
      intro i
      by_cases h : i < n
      · simpa only [put, dif_pos h] using
          (continuous_apply (π := fun _ : Fin n => UnitInt) (⟨i,h⟩ : Fin n))
      · simp only [put, dif_neg h]
        exact continuous_const
    let g := fun (z : Fin n → UnitInt) (i : Fin n) => F (put z) i
    have hg : Continuous g := continuous_pi fun i =>
      (continuous_apply i.val).comp (hc.comp hp)
    obtain ⟨z,hz⟩ := hb n g hg
    refine ⟨put z, ?_⟩
    intro i hi
    have hzi := congrFun hz ⟨i,hi⟩
    change F (put z) i = z ⟨i,hi⟩ at hzi
    exact hzi.trans (by simp [put, hi])
  choose q hq using hf
  obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq q
  refine ⟨p, ?_⟩
  funext i
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_pi_nhds.mp ((hc.tendsto p).comp hp) i) (tendsto_pi_nhds.mp hp i)
  exact (hφ.tendsto_atTop.eventually (eventually_ge_atTop (i+1))).mono fun n hn =>
    hq (φ n) i hn

end LimitPart

section CombinationPart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-! ## A majority on partial answer streams -/
abbrev Stream := ℕ → Option Bool
def full (z : Tape) : Stream := fun j => some (z j)
def supporters {I : Type*} [Fintype I] (v : I → Stream) (j : ℕ) (b : Bool) :=
  Finset.univ.filter fun i => v i j = some b

def majority {I : Type*} [Fintype I] (v : I → Stream) : Stream := fun j =>
  if 2048 < (supporters v j true).card then some true
  else if 2048 < (supporters v j false).card then some false
  else none

theorem majority_ok {I : Type*} [Fintype I] (hi : Fintype.card I = 4096)
    (v : I → Stream) (z : Tape) (J : Finset I) (hj : J.card < 2048)
    (hv : ∀ i ∉ J, v i = full z) : majority v = full z := by
  funext j
  have hs : Finset.univ ⊆ supporters v j (z j) ∪ J := by
    intro i _
    by_cases h : i ∈ J
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [hv i h]; rfl⟩)
  have hq := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,hi] at hq
  have hm : 2048 < (supporters v j (z j)).card := by omega
  cases he : z j with
  | true =>
    rw [he] at hm
    simp [majority,full,hm,he]
  | false =>
    rw [he] at hm
    have hs' : supporters v j true ⊆ J := by
      intro i h
      by_contra hn
      have ht := (Finset.mem_filter.mp h).2
      simp [hv i hn,full,he] at ht
    have hl := (Finset.card_le_card hs').trans_lt hj
    simp [majority,full,he,hm,not_lt_of_ge hl.le]

/-- The expansion input is supplied by variance_expands. The lookup
programs are represented by Q,R, the stream of A_x by full (A x).
All padded word lengths are prescribed in the conclusion. -/
theorem translates {L : Type*} {T : L → X → X} {S : Fin 4096 → X → X} {U : Set X}
    (ht : ∀ s, MeasurePreserving (T s) μ μ)
    (hs : ∀ i, Measurable (S i)) (hc : ∀ s i x, T s (S i x) = S i (T s x))
    (hx : varianceBound μ S) (hu : MeasurableSet U) (hμ : μ.real U ≤ η)
    {e : L} (he : T e = id) (words : ℕ → List L) (A : X → Tape)
    (Q : L → Fin 4096 → Stream → Stream) (R : Fin 4096 → Stream → Stream)
    (hq : ∀ x ∉ U, ∀ s i, Q s i (full (A x)) = full (A (S i (T s x))))
    (hr : ∀ x ∉ U, ∀ i, R i (full (A (S i x))) = full (A x)) :
    ∃ K : Set X, MeasurableSet K ∧ μ.real Kᶜ ≤ 8*η/3 ∧
      ∀ j x, x ∈ K → act T (words j) x ∈ K →
        runWord Q R majority (pad e (words j) (j+1)) (full (A x)) =
          full (A (act T (words j) x)) := by
  have hexp := variance_expands (by norm_num : ((4096:ℕ) : ℝ) = 4096) hs hx
  obtain ⟨K,hk,hK,h⟩ := uniform_padding ht hs hc hexp hu hμ he words
  refine ⟨K,hk,hK,?_⟩
  intro j x hx hy
  have hv := fun v x => majority_ok (Fintype.card_fin 4096) v (A x)
  have u := run_correct (fun y => full (A y)) Q R majority hv hq hr hc _ x (h j x hx hy)
  rw [act_pad he] at u
  exact u

end CombinationPart

section LookupPart
/-! ## Finite lookup from the pointwise choice of reduction codes -/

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
/-- The same approximation works if a measurable exceptional set can
be charged to part of the error budget. -/
theorem almost_lookup (E : ℕ → Set X) (hm : ∀ i, MeasurableSet (E i))
    {U : Set X} (hU : MeasurableSet U)
    (ht : ∀ x ∉ U, ∃ i, x ∈ E i) {ε : ℝ} (hε : μ.real U < ε) :
    ∃ (n : ℕ) (C : ℕ → Set X) (D : Set X), (∀ i, IsClopen (C i)) ∧
      MeasurableSet D ∧ μ.real D ≤ ε ∧ ∀ x ∉ D, x ∈ E (lookup n C x) := by
  have h : ∀ x, ∃ i, x ∈ E i ∪ U := by
    intro x
    by_cases hu : x ∈ U
    · exact ⟨0,Or.inr hu⟩
    obtain ⟨i,hi⟩ := ht _ hu
    exact ⟨i,Or.inl hi⟩
  obtain ⟨n,C,D,hc,hd,he,hout⟩ := finite_lookup (μ := μ) _ (fun i => (hm i).union hU) h
    (sub_pos.mpr hε)
  refine ⟨n,C,D ∪ U,hc,hd.union hU,(measureReal_union_le _ _).trans ?_,?_⟩
  · linarith
  · intro x hx
    exact (hout x (fun he => hx (Or.inl he))).resolve_right (fun hu => hx (Or.inr hu))

end Lookup

section LookupTranslation
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop] [μ.OuterRegular]
  {L : Type*} {T : L → X → X} {S : Fin 4096 → X → X}

/-- Table selectors may stall on a partial oracle. They inspect finitely
many bits when their input is a complete stream. -/
abbrev Reader (X : Type*) := ℕ → (ℕ → Set X) → Stream → Option ℕ

def selectQ (read : Reader X) (n : ℕ) (C : ℕ → Set X)
    (q : ℕ → L → Fin 4096 → Stream → Stream) (s : L) (i : Fin 4096) (z : Stream) :=
  match read n C z with
  | some j => q j s i z
  | none => fun _ => none

def selectR (back : Fin 4096 → Reader X) (n : ℕ) (C : ℕ → Set X)
    (r : ℕ → Fin 4096 → Stream → Stream) (i : Fin 4096) (z : Stream) :=
  match back i n C z with
  | some j => r j i z
  | none => fun _ => none

/-- One finite table suffices to select programs in both directions.
A natural number codes an entire tuple. E j is the measurable correctness
set of the tuple coded by j. Only a finite prefix of the list C is used.
On partial inputs the table selectors may return no index. -/
theorem from_pointwise (ht : ∀ s, MeasurePreserving (T s) μ μ)
    (hs : ∀ i, Measurable (S i)) (hc : ∀ s i x, T s (S i x) = S i (T s x))
    (hx : varianceBound μ S) {e : L} (he : T e = id)
    (words : ℕ → List L) (A : X → Tape) (read : Reader X)
    (back : Fin 4096 → Reader X)
    (hrd : ∀ n C, (∀ j, IsClopen (C j)) → ∀ x, read n C (full (A x)) = some (lookup n C x))
    (hbk : ∀ n C, (∀ j, IsClopen (C j)) → ∀ i x,
      back i n C (full (A (S i x))) = some (lookup n C x))
    (q : ℕ → L → Fin 4096 → Stream → Stream) (r : ℕ → Fin 4096 → Stream → Stream)
    (E : ℕ → Set X) (hm : ∀ j, MeasurableSet (E j)) (hex : ∃ U, MeasurableSet U ∧ μ.real U < η ∧ ∀ x ∉ U, ∃ j, x ∈ E j)
    (hq : ∀ j x, x ∈ E j → ∀ s i, q j s i (full (A x)) = full (A (S i (T s x))))
    (hr : ∀ j x, x ∈ E j → ∀ i, r j i (full (A (S i x))) = full (A x)) :
    ∃ (n : ℕ) (C : ℕ → Set X) (K : Set X), (∀ i, IsClopen (C i)) ∧
      MeasurableSet K ∧ μ.real Kᶜ ≤ 8*η/3 ∧
      ∀ j x, x ∈ K → act T (words j) x ∈ K →
        runWord (selectQ read n C q) (selectR back n C r) majority
          (pad e (words j) (j+1)) (full (A x)) =
          full (A (act T (words j) x)) := by
  obtain ⟨B,hB,hμB,hcover⟩ := hex
  obtain ⟨n,C,U,hc',hu,hμ,h⟩ := almost_lookup E hm hB hcover hμB
  have h1 : ∀ x ∉ U, ∀ s i, selectQ read n C q s i (full (A x)) =
      full (A (S i (T s x))) := by
    intro x hu s i
    rw [selectQ,hrd n C hc']
    exact hq _ x (h x hu) s i
  have h2 : ∀ x ∉ U, ∀ i, selectR back n C r i (full (A (S i x))) = full (A x) := by
    intro x hu i
    rw [selectR,hbk n C hc']
    exact hr _ x (h x hu) i
  obtain ⟨K,hkm,hk,hu'⟩ := translates ht hs hc hx hu hμ he words A _ _ h1 h2
  exact ⟨n,C,K,hc',hkm,hk,hu'⟩
end LookupTranslation

end LookupPart

section EnginePart
/-! ## Actions, programs, and selection of a table from pointwise reductions -/

section Engines
variable {X L : Type*} [TopologicalSpace X] [MeasurableSpace X]

structure Actions (L X : Type*) where
  T : L → X → X
  S : Fin 4096 → X → X
  e : L
  trivial : T e = id
  commute : ∀ s i x, T s (S i x) = S i (T s x)
  words : ℕ → List L
  d : ℕ → ℕ
  size : sizes d
  fwd : ∀ n, Fin (d n) → ℕ
  inv : ∀ n, Fin (d n) → ℕ
  undo : ∀ n i x, act T (words (inv n i)) (act T (words (fwd n i)) x) = x

namespace Actions
variable (a : Actions L X)
def sample (n : ℕ) (i : Fin (a.d n)) := act a.T (a.words (a.fwd n i))

structure Good (μ : Measure X) : Prop where
  preserves : ∀ s, MeasurePreserving (a.T s) μ μ
  right : ∀ i, Measurable (a.S i)
  varS : varianceBound μ a.S
  varT : ∀ n, varianceBound μ (a.sample n)

theorem positive (n : ℕ) : 0 < a.d n := by
  have h : (0:ℝ) < a.d n := by rw [a.size n]; positivity
  exact_mod_cast h
end Actions

abbrev Tuple (L : Type*) := (L → Fin 4096 → ℕ) × (Fin 4096 → ℕ)

/-- A listing of oracle machines, the coding of finite tuples of indices,
and the finite readers used by the proof. The reader hypotheses need only
hold on complete answers. The open sets are the positive bit computations. -/
structure Library (a : Actions L X) where
  pack : X → Tape → Tape
  packCont : Continuous (fun p : X × Tape => pack p.1 p.2)
  odd : ∀ y z j, pack y z (2*j+1) = z j
  machine : ℕ → Stream → Stream
  opens : ∀ j k b, IsOpen {z | machine j (full z) k = some b}
  tuple : ℕ → Tuple L
  allTuples : Function.Surjective tuple
  read : Reader X
  back : Fin 4096 → Reader X
  readOK : ∀ n C, (∀ j, IsClopen (C j)) → ∀ x z, read n C (full (pack x z)) = some (lookup n C x)
  backOK : ∀ n C, (∀ j, IsClopen (C j)) → ∀ i x z,
    back i n C (full (pack (a.S i x) z)) = some (lookup n C x)

namespace Library
variable {a : Actions L X} (P : Library a)
def A (W : X → Tape) (x : X) := P.pack x (W x)
def Q (j : ℕ) (s : L) (i : Fin 4096) := P.machine ((P.tuple j).1 s i)
def R (j : ℕ) (i : Fin 4096) := P.machine ((P.tuple j).2 i)
def program (u : ℕ) (C : ℕ → Set X) (j : ℕ) :=
  runWord (selectQ P.read u C P.Q) (selectR P.back u C P.R) majority
    (pad a.e (a.words j) (j+1))

def invariant (W : X → Tape) : Prop :=
  (∀ x s i, ∃ j, P.machine j (full (P.A W x)) = full (P.A W (a.S i (a.T s x)))) ∧
  (∀ x i, ∃ j, P.machine j (full (P.A W (a.S i x))) = full (P.A W x))

def works (W : X → Tape) (j : ℕ) : Set X :=
  {x | (∀ s i, P.Q j s i (full (P.A W x)) = full (P.A W (a.S i (a.T s x)))) ∧
       (∀ i, P.R j i (full (P.A W (a.S i x))) = full (P.A W x))}

theorem cover_at {W : X → Tape} {x : X}
    (hs : ∀ s i, ∃ j, P.machine j (full (P.A W x)) = full (P.A W (a.S i (a.T s x))))
    (hb : ∀ i, ∃ j, P.machine j (full (P.A W (a.S i x))) = full (P.A W x)) :
    ∃ j, x ∈ P.works W j := by
  choose q hq using hs
  choose r hr using hb
  obtain ⟨j,hj⟩ := P.allTuples (q,r)
  refine ⟨j,?_,?_⟩
  · simpa only [Q,hj] using hq
  · simpa only [R,hj] using hr

def sufficient (W : X → Tape) (μ : Measure X) :=
  ∃ U, MeasurableSet U ∧ μ.real U < η ∧ ∀ x ∉ U, ∃ j, x ∈ P.works W j

theorem cover {W : X → Tape} (hi : P.invariant W) (μ : Measure X) : P.sufficient W μ :=
  ⟨∅,MeasurableSet.empty,by norm_num [η],fun x _ => P.cover_at (hi.1 x) (hi.2 x)⟩

variable [BorelSpace X]
theorem measurable_run {u v : X → Tape} (hu : Measurable u) (hv : Measurable v) (j : ℕ) :
    MeasurableSet {x | P.machine j (full (u x)) = full (v x)} := by
  have eq : {x | P.machine j (full (u x)) = full (v x)} =
      ⋂ k : ℕ, ⋃ b : Bool, {x | P.machine j (full (u x)) k = some b} ∩ {x | v x k = b} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h k
      exact ⟨v x k,congrFun h k,rfl⟩
    · intro h
      funext k
      obtain ⟨b,hb,hk⟩ := h k
      rw [hb, full,hk]
  rw [eq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun b =>
    ((P.opens j k b).measurableSet.preimage hu).inter
      ((measurableSet_singleton b).preimage ((measurable_pi_iff.mp hv) k))

variable [Countable L] [SecondCountableTopology X] {μ : Measure X}
theorem measurable_works {W : X → Tape} (hw : Measurable W) (hg : a.Good μ) (j : ℕ) :
    MeasurableSet (P.works W j) := by
  have ha : Measurable (P.A W) :=
    P.packCont.measurable.comp (measurable_id.prodMk hw)
  have eq : P.works W j = (⋂ s, ⋂ i,
      {x | P.Q j s i (full (P.A W x)) = full (P.A W (a.S i (a.T s x)))}) ∩
    (⋂ i, {x | P.R j i (full (P.A W (a.S i x))) = full (P.A W x)}) := by
    ext x
    simp [works]
  rw [eq]
  exact (MeasurableSet.iInter fun s => MeasurableSet.iInter fun i =>
    P.measurable_run ha (ha.comp ((hg.right i).comp (hg.preserves s).measurable)) _).inter
    (MeasurableSet.iInter fun i => P.measurable_run (ha.comp (hg.right i)) ha _)

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop] [μ.OuterRegular]

theorem table {W : X → Tape} (hw : Measurable W) (hi : P.sufficient W μ) (hg : a.Good μ) :
    ∃ (u : ℕ) (C : ℕ → Set X) (K : Set X), (∀ i, IsClopen (C i)) ∧
      MeasurableSet K ∧ μ.real Kᶜ ≤ 8*η/3 ∧
      ∀ j x, x ∈ K → act a.T (a.words j) x ∈ K →
        P.program u C j (full (P.A W x)) = full (P.A W (act a.T (a.words j) x)) :=
  from_pointwise hg.preserves hg.right a.commute hg.varS a.trivial a.words
    (P.A W) P.read P.back (fun n C hc x => P.readOK n C hc x _)
    (fun n C hc i x => P.backOK n C hc i x _) P.Q P.R (P.works W)
    (P.measurable_works hw hg) hi (fun _ _ h => h.1) (fun _ _ h => h.2)

end Library
end Engines

end EnginePart

section CoinPart
/-! ## Independent bits, including deterministic coordinates -/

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

def move (e : Equiv.Perm I) (x : Space I) := x ∘ e

theorem move_pmp (p : I → UnitInt) (e : Equiv.Perm I) (he : ∀ i, p (e i) = p i) :
    MeasurePreserving (move e) (law p) (law p) := by
  have eq : move e = (MeasurableEquiv.piCongrLeft (fun _ => Bool) e.symm : Space I → Space I) := by
    funext x i
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => Bool) x (e i)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  rw [eq]
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Bool) e.symm).measurable,?_⟩
  have h : ∀ i, p (e.symm i) = p i := fun i => by simpa using (he (e.symm i)).symm
  have hm := Measure.infinitePi_map_piCongrLeft (fun i => coin (p i)) e.symm
  simpa only [h, law] using hm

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

end CoinPart

section ExpansionPart
/-! ## A finite expansion with coefficients continuous in the biases -/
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

theorem law_cont {E : Set (Space I)} (he : IsClopen E) :
    Continuous (fun p : I → UnitInt => (law p).real E) := by
  obtain ⟨s,hs⟩ := indicator_depends he
  obtain ⟨c,hc,hχ⟩ := expand_bits s _ hs
  have h : ∀ p, (law p).real E = c p ∅ := by
    intro p
    rw [← integral_indicator_one he.isOpen.measurableSet]
    exact mean_constant p _ (D := s.powerset) (by simp) (hχ p)
  simp_rw [h]
  exact hc _

end Bits

end ExpansionPart

section RepresentPart
/-! ## Orthogonal expansions and their behavior under reindexing -/
namespace Bits
variable {I : Type*} {p : I → UnitInt} {f g : Space I → ℝ}

structure Rep (p : I → UnitInt) (f : Space I → ℝ) where
  supp : Finset (Finset I)
  c : Finset I → ℝ
  out : ∀ s, s ∉ supp → c s = 0
  eq : ∀ x, f x = ∑ s ∈ supp, c s * chi p s x

theorem representation (p : I → UnitInt) {s : Finset I} (hf : depends f s) :
    ∃ r : Rep p f, ∅ ∈ r.supp := by
  obtain ⟨c,_,h⟩ := expand_bits s f hf
  let a := fun t => if t ∈ s.powerset then c p t else 0
  have he : ∀ x, f x = ∑ t ∈ s.powerset, a t * chi p t x := by
    intro x
    rw [h p x]
    exact Finset.sum_congr rfl fun t ht => by simp only [a,if_pos ht]
  exact ⟨⟨s.powerset,a,fun t ht => if_neg ht,he⟩, by change ∅ ∈ s.powerset; simp⟩

theorem weight_map (p : I → UnitInt) (e : Equiv.Perm I) (hp : ∀ i, p (e i) = p i)
    (s : Finset I) : weight p (s.map e.toEmbedding) = weight p s := by
  simp [weight,Finset.prod_map,hp]

theorem chi_map (p : I → UnitInt) (e : Equiv.Perm I) (hp : ∀ i, p (e i) = p i)
    (s : Finset I) (x : Space I) : chi p s (move e x) = chi p (s.map e.toEmbedding) x := by
  simp [chi,Finset.prod_map,hp,move,Function.comp_def]

namespace Rep
variable (r : Rep p f)

include r in
theorem cont : Continuous f := by
  rw [show f = fun x => ∑ s ∈ r.supp, r.c s * chi p s x from funext r.eq]
  exact continuous_finset_sum _ fun s _ => continuous_const.mul (chi_cont p s)

def energy (s : Finset I) := r.c s ^ 2 * weight p s

theorem nonneg (s : Finset I) : 0 ≤ r.energy s :=
  mul_nonneg (sq_nonneg _) (weight_nonneg _ _)

variable [Countable I]

theorem no_const {s : Finset I} (hf : depends f s) (hz : ∫ x, f x ∂law p = 0) :
    ∃ r : Rep p f, ∅ ∉ r.supp := by
  obtain ⟨R,hR⟩ := representation p hf
  have h0 : R.c ∅ = 0 := (mean_constant p f hR R.eq).symm.trans hz
  refine ⟨⟨R.supp.erase ∅, R.c,?_,?_⟩, Finset.notMem_erase _ _⟩
  · intro t ht
    by_cases he : t = ∅
    · rw [he,h0]
    · exact R.out t (fun h => ht (Finset.mem_erase.mpr ⟨he,h⟩))
  · intro x
    rw [R.eq x, ← Finset.add_sum_erase _ _ hR,h0,zero_mul, zero_add]

theorem moment (s : Finset I) :
    (∫ x, chi p s x * f x ∂law p) = r.c s * weight p s := by
  have h : ∀ x, chi p s x * f x =
      ∑ t ∈ r.supp, r.c t * (chi p s x * chi p t x) := by
    intro x
    rw [r.eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi : ∀ t ∈ r.supp, Integrable
      (fun x => r.c t * (chi p s x * chi p t x)) (law p) := fun t _ =>
    ((chi_cont p s).mul (chi_cont p t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.const_mul _
  simp_rw [h]
  rw [integral_finset_sum _ hi]
  simp_rw [integral_const_mul,chi_cross]
  by_cases hs : s ∈ r.supp
  · rw [Finset.sum_eq_single_of_mem s hs]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
  · rw [r.out s hs,zero_mul]
    exact Finset.sum_eq_zero fun t ht => by simp [show s ≠ t from fun e => hs (e ▸ ht)]

theorem pairing (w : Rep p g) (e : Equiv.Perm I) (hp : ∀ i, p (e i) = p i) :
    (∫ x, f (move e x) * g x ∂law p) =
      ∑ s ∈ r.supp, r.c s * w.c (s.map e.toEmbedding) * weight p s := by
  have h : ∀ x, f (move e x) * g x =
      ∑ s ∈ r.supp, r.c s * (chi p (s.map e.toEmbedding) x * g x) := by
    intro x
    rw [r.eq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [chi_map p e hp,mul_assoc]
  have hi : ∀ s ∈ r.supp, Integrable
      (fun x => r.c s * (chi p (s.map e.toEmbedding) x * g x)) (law p) := fun s _ =>
    ((chi_cont p _).mul w.cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.const_mul _
  simp_rw [h]
  rw [integral_finset_sum _ hi]
  exact Finset.sum_congr rfl fun s _ => by
    rw [integral_const_mul,w.moment,weight_map p e hp,mul_assoc]

theorem norm :
    (∫ x, (f x)^2 ∂law p) = ∑ s ∈ r.supp, r.energy s := by
  have h := r.pairing r (Equiv.refl I) (fun _ => rfl)
  simpa [move,energy,sq,Equiv.coe_refl,Function.comp_id] using h

end Rep
end Bits

end RepresentPart

section RowsPart
/-! ## Averaging by disjoint row swaps -/
namespace Bits
variable {I : Type*} {d : ℕ} {p : I → UnitInt}

/-- The rows are pairwise disjoint. Permutation i swaps its row
with the complement of that row. -/
structure Swaps (p : I → UnitInt) (d : ℕ) where
  e : Fin d → Equiv.Perm I
  keep : ∀ i j, p (e i j) = p j
  row : Fin d → Set I
  unique : ∀ j i k, j ∈ row i → j ∈ row k → i = k
  flip : ∀ i j, e i j ∈ row i ↔ j ∉ row i

namespace Swaps
variable (R : Swaps p d)
def mark (i : Fin d) (j : I) : ℝ := if j ∈ R.row i then 1 else 0
def fraction (i : Fin d) (s : Finset I) : ℝ := (∑ j ∈ s, R.mark i j) / s.card

theorem mark_le (j : I) : (∑ i, R.mark i j) ≤ 1 := by
  by_cases h : ∃ i, j ∈ R.row i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [mark,hi]
    · intro k _ hk
      exact if_neg (fun h => hk (R.unique j k i h hi))
  · push_neg at h
    simp [mark,h]

theorem nonnegative (i : Fin d) (s : Finset I) : 0 ≤ R.fraction i s :=
  div_nonneg (Finset.sum_nonneg fun j _ => by unfold mark; split <;> norm_num)
    (Nat.cast_nonneg _)

theorem total (s : Finset I) : (∑ i, R.fraction i s) ≤ 1 := by
  by_cases h : s = ∅
  · simp [h,fraction]
  have hs : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  simp only [fraction,← Finset.sum_div,Finset.sum_comm (s := Finset.univ) (t := s)]
  apply (div_le_iff₀ hs).mpr
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul] using
    (Finset.sum_le_sum (s := s) (fun j _ => R.mark_le j))

theorem swapped (i : Fin d) {s : Finset I} (h : s ≠ ∅) :
    R.fraction i (s.map (R.e i).toEmbedding) = 1 - R.fraction i s := by
  have hs : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have eq : ∀ j, R.mark i (R.e i j) = 1 - R.mark i j := by
    intro j
    by_cases hj : j ∈ R.row i <;> simp [mark,R.flip,hj]
  simp only [fraction,Finset.sum_map,Finset.card_map,Equiv.coe_toEmbedding,eq,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [sub_div,div_self hs.ne']

def factor (i : Fin d) (s : Finset I) := 1 + (d : ℝ) * R.fraction i s

theorem factor_nonneg (i : Fin d) (s : Finset I) : 0 ≤ R.factor i s :=
  add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (R.nonnegative _ _))

theorem total_factor (s : Finset I) : ∑ i, R.factor i s ≤ 2 * (d : ℝ) := by
  simp only [factor,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (R.total s) (Nat.cast_nonneg (α := ℝ) d)]

variable {f g : Space I → ℝ}

theorem factor_energy (r : Rep p f) :
    ∑ i, ∑ s ∈ r.supp, R.factor i s * r.energy s ≤
      2 * d * (∑ s ∈ r.supp, r.energy s) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (R.total_factor _) (r.nonneg s)

theorem move_energy (r : Rep p f) (w : Rep p g) (i : Fin d) :
    ∑ s ∈ r.supp, R.factor i (s.map (R.e i).toEmbedding) * w.energy (s.map (R.e i).toEmbedding)
      ≤ ∑ s ∈ w.supp, R.factor i s * w.energy s := by
  let h : Finset I ↪ Finset I := ⟨fun s => s.map (R.e i).toEmbedding,
    Finset.map_injective _⟩
  let F := fun s => R.factor i s * w.energy s
  have ho : ∀ s ∉ w.supp, F s = 0 := by
    intro s hs
    simp [F,Rep.energy,w.out s hs]
  have hh : (∑ s ∈ r.supp.map h, F s) ≤ ∑ s ∈ w.supp, F s := by
    calc
      _ ≤ ∑ s ∈ (r.supp.map h) ∪ w.supp, F s :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun s _ _ => mul_nonneg (R.factor_nonneg _ _) (w.nonneg _)
      _ = _ := (Finset.sum_subset Finset.subset_union_right fun s _ hs => ho s hs).symm
  rw [Finset.sum_map] at hh
  exact hh

theorem scalar {a b x y n : ℝ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : b = 1-a) :
    x*y ≤ (1+n*a)*x^2 + (1+n*b)*y^2/(4*n) := by
  have h₁ : x*y ≤ n*x^2 + y^2/(4*n) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*n)]
    nlinarith [sq_nonneg (2*n*x-y)]
  have h₂ : x*y ≤ x^2 + y^2/4 := by nlinarith [sq_nonneg (2*x-y)]
  have h : x*y ≤ a*(n*x^2 + y^2/(4*n)) + b*(x^2 + y^2/4) := by
    calc
      _ = a*(x*y)+b*(x*y) := by rw [he]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
  apply h.trans
  have h₃ : 0 ≤ b * (y^2/(4*n)) := by positivity
  have h₄ : 0 ≤ a * x^2 := by positivity
  rw [he] at h₃ ⊢
  have eq : (1+n*(1-a))*y^2/(4*n) = y^2/(4*n) + (1-a)*y^2/4 := by
    field_simp
    ring
  rw [eq]
  linarith

end Swaps
end Bits

end RowsPart

section CorrelationsPart
/-! ## The sum of correlations and the squared norm estimate -/

namespace Bits.Swaps
variable {I : Type*} {d : ℕ} {p : I → UnitInt} {f g : Space I → ℝ}
  (R : Swaps p d)

theorem term (hd : 0 < d) (r : Rep p f) (w : Rep p g) (i : Fin d)
    (s : Finset I) (hs : s ≠ ∅) :
    r.c s * w.c (s.map (R.e i).toEmbedding) * weight p s ≤
      R.factor i s * r.energy s +
      (R.factor i (s.map (R.e i).toEmbedding) * w.energy (s.map (R.e i).toEmbedding))/(4*d) := by
  have hn : (0:ℝ) < d := by exact_mod_cast hd
  have h := scalar (x := r.c s) (y := w.c (s.map (R.e i).toEmbedding))
    hn (R.nonnegative i s) (R.nonnegative i _) (R.swapped i hs)
  apply (mul_le_mul_of_nonneg_right h (weight_nonneg p s)).trans
  simp only [Rep.energy,weight_map p _ (R.keep i),factor]
  exact le_of_eq (by ring)

variable [Countable I]

theorem correlation (hd : 0 < d) (r : Rep p f) (w : Rep p g) (hr : ∅ ∉ r.supp)
    (i : Fin d) :
    (∫ x, f (move (R.e i) x) * g x ∂law p) ≤
      ∑ s ∈ r.supp, R.factor i s * r.energy s +
      (∑ s ∈ w.supp, R.factor i s * w.energy s)/(4*d) := by
  rw [r.pairing w _ (R.keep i)]
  apply le_trans _ (add_le_add le_rfl (div_le_div_of_nonneg_right
    (R.move_energy r w i) (by positivity : 0 ≤ 4*(d:ℝ))))
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s hs => R.term hd r w i s (fun h => hr (h ▸ hs))

def sumMoved (f : Space I → ℝ) (x : Space I) := ∑ i, f (move (R.e i) x)

theorem moved_depends {s : Finset I} (hf : depends f s) :
    depends (R.sumMoved f) (Finset.univ.biUnion fun i => s.map (R.e i).toEmbedding) := by
  intro x y h
  apply Finset.sum_congr rfl
  intro i _
  apply hf
  intro j hj
  exact h _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩)

theorem move_cont (e : Equiv.Perm I) : Continuous (move e) :=
  continuous_pi fun i => continuous_apply (e i)

theorem norm_sum (hd : 0 < d) {s : Finset I} (hf : depends f s)
    (hz : ∫ x, f x ∂law p = 0) :
    (∫ x, (R.sumMoved f x)^2 ∂law p) ≤
      4 * (d : ℝ) * ∫ x, (f x)^2 ∂law p := by
  have hn : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨r,hr⟩ := Rep.no_const hf hz
  obtain ⟨w,_⟩ := representation p (R.moved_depends hf)
  have eq : ∀ x, (R.sumMoved f x)^2 =
      ∑ i, f (move (R.e i) x) * R.sumMoved f x := by
    intro x
    rw [← Finset.sum_mul,sq]; rfl
  have hi : ∀ i ∈ Finset.univ, Integrable
      (fun x => f (move (R.e i) x) * R.sumMoved f x) (law p) :=
    fun i _ => ((r.cont.comp (move_cont _)).mul w.cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have id : (∫ x, (R.sumMoved f x)^2 ∂law p) =
      ∑ i, ∫ x, f (move (R.e i) x) * R.sumMoved f x ∂law p := by
    simp_rw [eq]
    exact integral_finset_sum _ hi
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => R.correlation hd r w hr i)
  rw [← id,Finset.sum_add_distrib,← Finset.sum_div] at h
  have h' := h.trans (add_le_add (R.factor_energy r)
    (div_le_div_of_nonneg_right (R.factor_energy w) (by positivity)))
  rw [← r.norm,← w.norm] at h'
  have hdiv : ∀ z : ℝ, 2 * d * z / (4 * d) = z / 2 := by
    intro z; field_simp; ring
  rw [hdiv] at h'
  linarith

end Bits.Swaps

end CorrelationsPart

section ApproxPart
/-! ## Passing from finite functions to Borel events -/
section Approximation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : ℕ} {S : Fin d → X → X}

theorem freq_range (hd : 0 < d) (S : Fin d → X → X) (E : Set X) (x : X) :
    0 ≤ freq S E x ∧ freq S E x ≤ 1 := by
  have h : (hits S E x).card ≤ d := by
    simpa [hits] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => S i x ∈ E)
  unfold freq
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)⟩

theorem variance_int (hd : 0 < d) (hs : ∀ i, Measurable (S i))
    {E : Set X} (he : MeasurableSet E) :
    Integrable (fun x => (freq S E x - μ.real E)^2) μ := by
  apply (integrable_const (1:ℝ)).mono
  · exact (((meas_freq hs he).sub measurable_const).pow_const 2).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_one]
    have hr := freq_range hd S E x
    have hp : μ.real E ≤ 1 := measureReal_le_one
    have hq : 0 ≤ μ.real E := measureReal_nonneg
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + (freq S E x - μ.real E))
      (by linarith : 0 ≤ 1 - (freq S E x - μ.real E))]

theorem vary_square {a b c ε : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (h : |b-c| ≤ ε) :
    (a-b)^2 ≤ (a-c)^2 + 2*ε := by
  have hz : |2*a-c-b| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hm : (a-b)^2 - (a-c)^2 = -(2*a-c-b)*(b-c) := by ring
  have he : (a-b)^2 - (a-c)^2 ≤ 2*ε := by
    rw [hm]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_neg]
    exact mul_le_mul hz h (abs_nonneg _) (by norm_num)
  linarith

theorem vary_measure {a b ε : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : |a-b| ≤ ε) (hd : 0 < d) :
    4*b*(1-b)/d ≤ 4*a*(1-a)/d + 4*ε := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : |b+a-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : b*(1-b)-a*(1-a) ≤ ε := by
    rw [show b*(1-b)-a*(1-a) = (b+a-1)*(a-b) by ring]
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hz h (abs_nonneg _) (by norm_num)
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by linarith : (0:ℝ) < d)]
  nlinarith [mul_le_mul_of_nonneg_left hd1 ((abs_nonneg _).trans h)]

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [BorelSpace X]

theorem from_clopens (hd : 0 < d) (hs : ∀ i, MeasurePreserving (S i) μ μ)
    (hf : ∀ C : Set X, IsClopen C →
      ∫ x, (freq S C x - μ.real C)^2 ∂μ ≤ 4 * μ.real C * (1 - μ.real C) / d) :
    varianceBound μ S := by
  intro E he
  have hS : ∀ i, Measurable (S i) := fun i => (hs i).measurable
  refine ⟨variance_int hd hS he, le_of_forall_pos_le_add ?_⟩
  intro ε hε
  let r := ε / ((d:ℝ)+6)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C,hc,hδ⟩ := clopen_error (μ := μ) he hr
  have hcm := hc.isOpen.measurableSet
  let A := ⋃ i, S i ⁻¹' symmDiff E C
  have hm : MeasurableSet A := MeasurableSet.iUnion fun i =>
    (he.symmDiff hcm).preimage (hS i)
  have ha : μ.real A ≤ d*r := by
    apply (measureReal_iUnion_fintype_le _).trans
    have hh : ∀ i, μ.real (S i ⁻¹' symmDiff E C) ≤ r := by
      intro i
      rw [(hs i).measureReal_preimage (he.symmDiff hcm).nullMeasurableSet]
      exact hδ
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  have hdiff := (abs_measureReal_sub_le_measureReal_symmDiff
    he.nullMeasurableSet hcm.nullMeasurableSet).trans hδ
  have hE : 0 ≤ μ.real E ∧ μ.real E ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hC : 0 ≤ μ.real C ∧ μ.real C ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hpt : (fun x => (freq S E x - μ.real E)^2) ≤
      fun x => (freq S C x - μ.real C)^2 + 2*r + A.indicator (fun _ => (1:ℝ)) x := by
    intro x
    simp only
    have h0 := freq_range hd S E x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      have hz : (freq S E x - μ.real E)^2 ≤ 1 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + (freq S E x - μ.real E))
          (by linarith : 0 ≤ 1 - (freq S E x - μ.real E))]
      linarith [sq_nonneg (freq S C x - μ.real C)]
    · have heq : hits S E x = hits S C x := by
        ext i
        rw [mem_hits,mem_hits]
        have h' : S i x ∉ symmDiff E C := fun ht => h (Set.mem_iUnion.mpr ⟨i,ht⟩)
        rw [Set.symmDiff_def] at h'
        exact ⟨fun hE => by_contra fun hC => h' (Or.inl ⟨hE,hC⟩),
          fun hC => by_contra fun hE => h' (Or.inr ⟨hC,hE⟩)⟩
      have hfq : freq S E x = freq S C x := by simp only [freq,heq]
      rw [Set.indicator_of_notMem h,add_zero,← hfq]
      exact vary_square h0 hE hC hdiff
  have h1 := variance_int (μ := μ) hd hS hcm
  have h2 := integrable_const (μ := μ) (2*r)
  have h3 := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  have hstep := integral_mono (variance_int hd hS he) ((h1.add h2).add h3) hpt
  have h12 : Integrable (fun x => (freq S C x - μ.real C)^2 + 2*r) μ := h1.add h2
  simp only [Pi.add_apply] at hstep
  rw [integral_add h12 h3, integral_add h1 h2, integral_const,
    integral_indicator_const _ hm,measureReal_univ_eq_one,one_smul,smul_eq_mul,mul_one] at hstep
  have hu := (hf C hc).trans (vary_measure hE hC hdiff hd)
  have heq : ((d:ℝ)+6)*r = ε := mul_div_cancel₀ _ (by positivity)
  linarith

end Approximation

end ApproxPart

section RowsVariancePart
namespace Bits.Swaps
variable {I : Type*} [Countable I] {p : I → UnitInt} {d : ℕ} (R : Swaps p d)

theorem variance (hd : 0 < d) :
    varianceBound (law p) (fun i => move (R.e i)) := by
  have hn : (0:ℝ) < d := by exact_mod_cast hd
  apply from_clopens hd (fun i => move_pmp p (R.e i) (R.keep i))
  intro C hc
  let q := (law p).real C
  let f := fun x => C.indicator (fun _ => (1:ℝ)) x - q
  have hm := hc.isOpen.measurableSet
  have hi := (integrable_const (μ := law p) (1:ℝ)).indicator hm
  have hi' : ∫ x, C.indicator (fun _ => (1:ℝ)) x ∂law p = q := integral_indicator_one hm
  have hz : ∫ x, f x ∂law p = 0 := by
    unfold f
    rw [integral_sub hi (integrable_const q),hi',integral_const,measureReal_univ_eq_one,
      one_smul, sub_self]
  have hsq : ∫ x, (f x)^2 ∂law p = q*(1-q) := by
    have eq : ∀ x, (f x)^2 = (1-2*q)*C.indicator (fun _ => (1:ℝ)) x + q^2 := by
      intro x
      by_cases h : x ∈ C <;> simp [f,h]
      ring
    simp_rw [eq]
    rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,hi',
      integral_const,measureReal_univ_eq_one,one_smul]
    ring
  obtain ⟨s,hs⟩ := indicator_depends hc
  have hf : depends f s := fun x y h => congrArg (· - q) (hs x y h)
  have h := R.norm_sum hd hf hz
  let T := fun i => move (R.e i)
  have heq : ∀ x, (R.sumMoved f x)^2 = (d:ℝ)^2 * (freq T C x - q)^2 := by
    intro x
    rw [← mul_pow,mul_sub]
    unfold sumMoved f
    rw [Finset.sum_sub_distrib]
    have he : ∑ i, C.indicator (fun _ => (1:ℝ)) (move (R.e i) x) =
        ((hits T C x).card : ℝ) := by
      simp only [T,hits,Set.indicator,Finset.sum_boole]
    rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,freq,
      mul_div_cancel₀ _ hn.ne']
  simp_rw [heq] at h
  rw [integral_const_mul,hsq] at h
  change (∫ x, (freq T C x - q)^2 ∂law p) ≤ 4 * q * (1-q) / (d:ℝ)
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hn
  linarith

end Bits.Swaps

end RowsVariancePart

section GridPart
/-! ## Two commuting families on the concrete coordinate space -/
namespace Grid
open Bits
abbrev Track := ℤ × ℕ
abbrev Index := Track × Track × ℕ
abbrev X := Space Index
abbrev Code := ℕ ≃ {i : ℤ // i ≠ 0} × ℕ

def bias (p : Cube) (j : Index) := p j.2.2
def μ (p : Cube) := law (bias p)
instance prob (p : Cube) : IsProbabilityMeasure (μ p) := law_prob _

def step (n : ℤ) : Equiv.Perm Track := (Equiv.addRight n).prodCongr (Equiv.refl ℕ)

theorem step_apply (n : ℤ) (x : Track) : step n x = (x.1+n,x.2) := rfl

variable (c : Code)
def exchange (x : Track) : Track :=
  if h : x.1 = 0 then ((c x.2).1.val,(c x.2).2) else (0,c.symm (⟨x.1,h⟩,x.2))

theorem exchange_twice : Function.Involutive (exchange c) := by
  rintro ⟨z,k⟩
  by_cases h : z = 0
  · subst z
    simp [exchange,(c k).1.property]
  · simp [exchange,h]

def turn (n : ℕ) : Equiv.Perm Track :=
  ((step (-(n:ℤ))).trans (Function.Involutive.toPerm _ (exchange_twice c))).trans (step n)

theorem turn_apply (n : ℕ) (x : Track) :
    turn c n x = step n (exchange c (step (-(n:ℤ)) x)) := rfl

theorem turn_twice (n : ℕ) (x : Track) : turn c n (turn c n x) = x := by
  have hm : ∀ u, step (-(n:ℤ)) (step n u) = u := by
    intro u; simp [step_apply]
  rw [turn_apply,turn_apply,hm,exchange_twice c]
  simp [step_apply]

theorem turn_shift (n : ℕ) (x : Track) :
    step 1 (turn c n (step (-1) x)) = turn c (n+1) x := by
  rw [turn_apply,turn_apply]
  have h : step (-(n:ℤ)) (step (-1) x) = step (-((n+1:ℕ):ℤ)) x := by
    simp only [step_apply, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩
  rw [h]
  simp [step_apply,add_assoc]

theorem turn_row (n : ℕ) (x : Track) : (turn c n x).1 = n ↔ x.1 ≠ n := by
  have hex : ∀ u, (exchange c u).1 = 0 ↔ u.1 ≠ 0 := by
    intro u
    by_cases h : u.1 = 0
    · simp [exchange,h,(c u.2).1.property]
    · simp [exchange,h]
  rw [turn_apply,step_apply]
  simp [hex,step_apply,← sub_eq_add_neg,sub_eq_zero]

def first (e : Equiv.Perm Track) : Equiv.Perm Index :=
  e.prodCongr (Equiv.refl _)
def second (e : Equiv.Perm Track) : Equiv.Perm Index :=
  (Equiv.refl _).prodCongr (e.prodCongr (Equiv.refl _))

def left (p : Cube) (d : ℕ) : Swaps (bias p) d where
  e i := first (turn c i)
  keep _ _ := rfl
  row i := {j | j.1.1 = (i.val:ℤ)}
  unique := by
    intro j i k hi hk
    change j.1.1 = (i.val:ℤ) at hi
    change j.1.1 = (k.val:ℤ) at hk
    omega
  flip i j := turn_row c i j.1

def right (p : Cube) (d : ℕ) : Swaps (bias p) d where
  e i := second (turn c i)
  keep _ _ := rfl
  row i := {j | j.2.1.1 = (i.val:ℤ)}
  unique := by
    intro j i k hi hk
    change j.2.1.1 = (i.val:ℤ) at hi
    change j.2.1.1 = (k.val:ℤ) at hk
    omega
  flip i j := turn_row c i j.2.1

inductive Letter | stay | up | down | swap
  deriving Fintype

def letter : Letter → Equiv.Perm Track
  | .stay => Equiv.refl _
  | .up => step 1
  | .down => step (-1)
  | .swap => turn c 0

def T (l : Letter) := move (first (letter c l))
def S (i : Fin 4096) := move (second (turn c i))
def words : ℕ → List Letter
  | 0 => [.swap]
  | n+1 => .up :: (words n ++ [.down])

theorem do_append (u v : List Letter) (x : X) :
    act (T c) (u++v) x = act (T c) v (act (T c) u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons l u ih => exact ih (T c l x)

theorem do_word (n : ℕ) : act (T c) (words n) = move (first (turn c n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x j
    rw [words,act,Function.comp_apply,do_append,ih]
    change x (step 1 (turn c n (step (-1) j.1)),j.2) = x (turn c (n+1) j.1,j.2)
    rw [turn_shift]

def actions : Actions Letter X where
  T := T c
  S := S c
  e := .stay
  trivial := rfl
  commute _ _ _ := rfl
  words := words
  d n := 8589934592 * 2^n
  size := by intro n; push_cast; rfl
  fwd _ i := i.val
  inv _ i := i.val
  undo := by
    intro n i x
    simp only [do_word]
    funext j
    change x (turn c i.val (turn c i.val j.1),j.2) = x j
    rw [turn_twice]

theorem good (p : Cube) : (actions c).Good (μ p) where
  preserves l := move_pmp (bias p) _ (fun _ => rfl)
  right i := (move_pmp (bias p) (second (turn c i)) (fun _ => rfl)).measurable
  varS := (right c p 4096).variance (by decide)
  varT := by
    intro n
    have heq : (actions c).sample n = (fun i => move ((left c p ((actions c).d n)).e i)) := by
      funext i
      exact do_word c i.val
    rw [heq]
    exact (left c p _).variance ((actions c).positive n)

theorem cont (E : Set X) (he : IsClopen E) : Continuous (fun p => (μ p).real E) :=
  (law_cont he).comp (continuous_pi fun i => continuous_apply i.2.2)

end Grid

end GridPart

section ParameterPart
/-! ## Uniform estimation of all biases from a single array -/
namespace Grid
open Bits

def atCol (k : ℕ) : ℕ ↪ Finset Index where
  toFun i := {((0,i),(0,0),k)}
  inj' := by
    intro i j h
    simpa using h

def countOn (k N : ℕ) (x : X) := ∑ i ∈ Finset.range N, digit (x ((0,i),(0,0),k))

theorem count_rep (p : Cube) (k N : ℕ) :
    ∃ r : Rep (bias p) (fun x => countOn k N x - N*(p k).val),
      ∑ s ∈ r.supp, r.energy s = N * var (p k) := by
  let s := (Finset.range N).map (atCol k)
  let a := fun t => if t ∈ s then (1:ℝ) else 0
  have ha : ∀ t ∈ s, a t = 1 := fun t ht => if_pos ht
  have h : ∀ x, countOn k N x - N * (p k).val =
      ∑ t ∈ s, a t * chi (bias p) t x := by
    intro x
    rw [Finset.sum_congr (s₁ := s) (s₂ := s) (g := fun t => chi (bias p) t x)
      rfl (fun t ht => by rw [ha t ht,one_mul])]
    simp [s, Finset.sum_map, atCol,chi,Bits.center,bias,Finset.sum_sub_distrib,countOn]
  refine ⟨⟨s,a,fun _ ht => if_neg ht,h⟩,?_⟩
  change (∑ t ∈ s, (a t)^2 * weight (bias p) t) = _
  have eq : ∀ t ∈ s, (a t)^2 * weight (bias p) t = var (p k) := by
    intro t ht
    rw [ha t ht]
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    simp [atCol,weight,bias]
  rw [Finset.sum_congr rfl eq]
  simp [s]

end Grid
end ParameterPart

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

section VotingPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Compiling the recursive vote and its prescribed words -/
open Grid (Letter words)
abbrev Branch := Fin 4096

variable {I : Type} [Fintype I]
theorem majority_iff (hI : Fintype.card I = 4096) (v : I → Stream) (a : Atom) :
    majority v a.1 = some a.2 ↔ 2048 < (supporters v a.1 a.2).card := by
  have disj : Disjoint (supporters v a.1 true) (supporters v a.1 false) := by
    rw [Finset.disjoint_left]
    intro i ht hf
    have h := (Finset.mem_filter.mp ht).2.symm.trans (Finset.mem_filter.mp hf).2
    exact (by decide : true ≠ false) (Option.some.inj h)
  have le : (supporters v a.1 true).card + (supporters v a.1 false).card ≤ 4096 := by
    rw [← Finset.card_union_of_disjoint disj]
    exact (Finset.card_le_univ _).trans (le_of_eq hI)
  cases h : a.2 with
  | true =>
    by_cases ht : 2048 < (supporters v a.1 true).card
    · simp [majority,ht]
    · simp [majority,ht]
  | false =>
    by_cases hf : 2048 < (supporters v a.1 false).card
    · have ht : ¬2048 < (supporters v a.1 true).card := by omega
      simp [majority,hf,ht]
    · simp [majority,hf]

theorem compile_step (hI : Fintype.card I = 4096) {Q R : I → O → O}
    (hq : ∀ i, effective (Q i)) (hr : ∀ i, effective (R i)) :
    ∃ w : Code → Code, Primrec w ∧ ∀ c F, represents c F →
      represents (w c) (fun z => majority (fun i => R i (F (Q i z)))) := by
  choose r h h' using fun i => compile_branch (hq i) (hr i)
  obtain ⟨w,hw,hc⟩ := (Positive.threshold 2048 h).compile
  refine ⟨w,hw,?_⟩
  intro c F hf a z
  rw [hc, majority_iff hI]
  simp only [fun i => h' i c F hf, supporters]

def decodeLetter (n : ℕ) : Letter :=
  if n = 0 then .stay else if n = 1 then .up else if n = 2 then .down else .swap

def instructions (j : ℕ) :=
  List.replicate (j+1) 0 ++ (List.replicate j 1 ++ [3] ++ List.replicate j 2)

theorem instr_eq (j : ℕ) : (instructions j).map decodeLetter = pad Letter.stay (words j) (j+1) := by
  have hp : ∀ n, pad Letter.stay (words j) n = List.replicate n Letter.stay ++ words j := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pad,ih,List.replicate_succ,List.cons_append]
  have hw : words j = List.replicate j Letter.up ++ [.swap] ++ List.replicate j Letter.down := by
    clear hp
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [words,ih,List.replicate_succ,List.replicate_succ' (n := j) (a := Letter.down)]
      simp
  rw [hp,hw]
  simp [instructions,decodeLetter]

@[fun_prop] theorem preplicate {A B : Type} [Primcodable A] [Primcodable B]
    {n : A → ℕ} {b : A → B} (hn : Primrec n) (hb : Primrec b) :
    Primrec (fun x => List.replicate (n x) (b x)) := by
  have h : Primrec (fun x => (List.range (n x)).map (fun _ => b x)) := by fun_prop
  exact h.of_eq (fun x => by simp)

theorem instructions_pr : Primrec instructions := by unfold instructions; fun_prop

theorem compile_words (hI : Fintype.card I = 4096) {Q : Letter → I → O → O} {R : I → O → O}
    (hq : ∀ l i, effective (Q l i)) (hr : ∀ i, effective (R i)) :
    ∃ w : ℕ → Code, Primrec w ∧ ∀ j, represents (w j)
      (runWord Q R majority (pad Letter.stay (words j) (j+1))) := by
  choose step hs he using fun l => compile_step hI (hq l) hr
  obtain ⟨start,hstart⟩ := effective.has_code effective_id
  let instruction := fun (n : ℕ) (c : Code) => step (decodeLetter n) c
  have hi : Primrec (fun a : ℕ × Code => instruction a.1 a.2) := by
    have h : Primrec (fun a : ℕ × Code =>
        select (a.1 = 0) (step .stay a.2)
        (select (a.1 = 1) (step .up a.2)
          (select (a.1 = 2) (step .down a.2) (step .swap a.2)))) := by
      have h0 := hs .stay
      have h1 := hs .up
      have h2 := hs .down
      have h3 := hs .swap
      fun_prop
    apply h.of_eq
    intro a
    unfold instruction decodeLetter select
    split_ifs <;> rfl
  have hrun : ∀ w : List ℕ, represents (w.foldr instruction start)
      (runWord Q R majority (w.map decodeLetter)) := by
    intro w
    induction w with
    | nil => exact hstart
    | cons l w ih => exact he (decodeLetter l) _ _ ih
  refine ⟨fun j => (instructions j).foldr instruction start,?_,?_⟩
  · exact pfold (h := fun _ => instruction) instructions_pr (Primrec.const _)
      (hi.comp Primrec.snd)
  · intro j
    rw [← instr_eq j]
    exact hrun _

end Effective

end VotingPart

section AddressPart
namespace Effective
open Nat.Partrec Encodable
/-! ## Coding the array and joined tapes -/

structure Address (c : Grid.Code) where
  key : ℕ ≃ Grid.Index
  sample : Primrec (fun a : ℕ × ℕ => key.symm ((0,a.2),(0,0),a.1))
  shift : Primrec (fun a : ℕ × ℕ =>
    key.symm (Grid.first (Grid.turn c a.1) (key a.2)))
  child : ∀ i : ℕ, Primrec (fun j => key.symm (Grid.second (Grid.turn c i) (key j)))
  left : ∀ l, Primrec (fun j => key.symm (Grid.first (Grid.letter c l) (key j)))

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

theorem test_exists {E : Set Tape} (h : IsClopen E) : ∃ u : Test, event u = E := by
  obtain ⟨s,hs⟩ := Bits.finite_bits h
  let clause := fun x : E => s.toList.map fun j => (j,x.val j)
  have heq : ∀ x : E, ∀ y, y ∈ event [clause x] ↔ ∀ j ∈ s, y j = x.val j := by
    intro x y
    change (∃ r ∈ [clause x], allYes (given y) r) ↔ _
    simp only [List.mem_singleton,exists_eq_left,allYes,clause,List.forall_mem_map,
      given,Option.some.injEq,Finset.mem_toList]
  have cov : E ⊆ ⋃ x : E, event [clause x] :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(heq _ _).mpr (fun _ _ => rfl)⟩
  obtain ⟨F,hF⟩ := h.isClosed.isCompact.elim_finite_subcover _
    (fun x => (event_clopen [clause x]).isOpen) cov
  refine ⟨F.toList.map clause,Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨r,hr,h'⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    have hxy := (heq x y).mp ⟨_,List.mem_singleton.mpr rfl,h'⟩
    exact hs x.val y (fun j hj => (hxy j hj).symm) x.property
  · intro y hy
    obtain ⟨x,hx,r,hr,hry⟩ := Set.mem_iUnion₂.mp (hF hy)
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨clause x,List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩,hry⟩

theorem positive_open {p : Atom → O → Prop} (h : Positive p) (a : Atom) :
    IsOpen {z : Tape | p a (given z)} := by
  obtain ⟨u,_,hu⟩ := h
  have he : {z : Tape | p a (given z)} = ⋃ s, event (u (a,s)) := by
    ext z; simp only [hu,Set.mem_setOf_eq,Set.mem_iUnion,event]
  rw [he]
  exact isOpen_iUnion fun s => (event_clopen _).isOpen

namespace Address
variable {c : Grid.Code} (A : Address c)
def tape (x : Grid.X) : Tape := fun i => x (A.key i)
def array (y : Tape) : Grid.X := fun i => y (A.key.symm i)
def pack (x : Grid.X) (y : Tape) := join (A.tape x) y
def unpack (z : Tape) : Grid.X × Tape :=
  (A.array (fun i => z (2*i)),fun i => z (2*i+1))

@[simp] theorem array_tape (x : Grid.X) : A.array (A.tape x) = x := by
  ext; simp [array,tape]
@[simp] theorem tape_array (x : Tape) : A.tape (A.array x) = x := by
  ext; simp [array,tape]
@[simp] theorem unpack_pack (x : Grid.X) (y : Tape) :
    A.unpack (A.pack x y) = (x,y) := by
  simp [pack,unpack]
@[simp] theorem pack_unpack (z : Tape) :
    A.pack (A.unpack z).1 (A.unpack z).2 = z := by
  simp [pack,unpack,join_split]

theorem packCont : Continuous (fun p : Grid.X × Tape => A.pack p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold pack join tape
  split
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd

theorem unpackCont : Continuous A.unpack :=
  (continuous_pi (fun _ => continuous_apply _)).prodMk
    (continuous_pi (fun _ => continuous_apply _))

theorem arrayCont : Continuous A.array := continuous_pi fun _ => continuous_apply _
theorem tapeCont : Continuous A.tape := continuous_pi fun _ => continuous_apply _

end Address
end Effective

end AddressPart

section CataloguePart
namespace Effective
open Nat.Partrec Encodable

/-! ## Deciding extensional equality of finite tests -/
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

def same (u v : Test) : Prop :=
  incompatible (both u (negative v) ++ both v (negative u))

@[fun_prop] theorem same_pr {A : Type} [Primcodable A] {f g : A → Test}
    (hf : Primrec f) (hg : Primrec g) :
    Check (fun a => same (f a) (g a)) := by
  unfold same
  apply incompatible_pr.comp
  fun_prop

theorem same_iff (u v : Test) : same u v ↔ event u = event v := by
  rw [same,incompatible_iff, Set.ext_iff]
  simp only [yes_append,yes_both,total_negative,event,Set.mem_setOf_eq]
  exact forall_congr' fun x => by tauto

end Effective
end CataloguePart

section ReaderRealPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Realizing the finite table with queries on a partial stream -/
open Grid (Letter)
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

theorem lookup_support {f : Tape → Grid.X} (hf : Continuous f) (n : ℕ)
    {C : ℕ → Set Grid.X} (hc : ∀ i, IsClopen (C i)) :
    ∃ s, localOn s (fun z => lookup n C (f z)) := by
  choose B hB using fun i => Bits.finite_bits ((hc i).preimage hf)
  refine ⟨(Finset.range n).biUnion B,?_⟩
  intro x y h
  have he : (Finset.range n).filter (fun i => f x ∈ C i) =
      (Finset.range n).filter (fun i => f y ∈ C i) := by
    apply Finset.filter_congr
    intro i hi
    have hb : ∀ j ∈ B i, x j = y j :=
      fun j hj => h _ (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
    exact ⟨hB i x y hb,hB i y x (fun j hj => (hb j hj).symm)⟩
  let g := fun w : Finset ℕ => if hw : w.Nonempty then w.min' hw else 0
  exact congrArg g he

def makeReader (f : Tape → Grid.X) : Reader Grid.X := fun n C z =>
  let r := fun w => lookup n C (f w)
  if h : ∃ s, localOn s r then readAt h.choose r z else none

theorem makeReader_given {f : Tape → Grid.X} (hf : Continuous f) (n : ℕ)
    {C : ℕ → Set Grid.X} (hc : ∀ i, IsClopen (C i)) (x : Tape) :
    makeReader f n C (given x) = some (lookup n C (f x)) := by
  simp only [makeReader,dif_pos (lookup_support hf n hc), readAt_given]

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

theorem table_select {f : Tape → Grid.X} (hf : Continuous f) (n : ℕ)
    {C : ℕ → Set Grid.X} (hc : ∀ i, IsClopen (C i)) {g : ℕ → O → O}
    (hg : ∀ j, effective (g j)) : effective (selectMachine (makeReader f n C) g) := by
  have h := lookup_support hf n hc
  have he : makeReader f n C = readAt h.choose (fun z => lookup n C (f z)) := by
    funext z
    simp only [makeReader,dif_pos h]
  rw [he]
  exact finite_select h.choose_spec hg

namespace Address
variable {c : Grid.Code} (A : Address c)

def front (z : Tape) := (A.unpack z).1
def reverseChild (i : Branch) (z : Tape) := Grid.S c i (A.front z)

theorem frontCont : Continuous A.front := continuous_fst.comp A.unpackCont
theorem revCont (i : Branch) : Continuous (A.reverseChild i) :=
  (Bits.Swaps.move_cont (Grid.second (Grid.turn c i))).comp A.frontCont

theorem rev_eq (i : Branch) (x : Grid.X) (z : Tape) :
    A.reverseChild i (A.pack (Grid.S c i x) z) = x := by
  rw [reverseChild,front,unpack_pack]
  funext j
  change x (j.1,Grid.turn c i (Grid.turn c i j.2.1),j.2.2) = x j
  rw [Grid.turn_twice]

def tuples : ℕ → Tuple Letter := (exists_surjective_nat (Tuple Letter)).choose

def library : Library (Grid.actions c) where
  pack := A.pack
  packCont := A.packCont
  odd _ _ _ := join_odd _ _ _
  machine := machines
  opens j k b := positive_open (machines_eff j) (k,b)
  tuple := tuples
  allTuples := (exists_surjective_nat (Tuple Letter)).choose_spec
  read := makeReader A.front
  back i := makeReader (A.reverseChild i)
  readOK n C hc x z := by
    rw [show full = given from rfl,makeReader_given A.frontCont n hc,front,unpack_pack]
  backOK n C hc i x z := by
    change makeReader (A.reverseChild i) n C (given (A.pack (Grid.S c i x) z)) = _
    rw [makeReader_given (A.revCont i) n hc, A.rev_eq]

theorem program_code (n : ℕ) {C : ℕ → Set Grid.X} (hc : ∀ i, IsClopen (C i)) :
    ∃ f : ℕ → Code, Primrec f ∧ ∀ j, represents (f j) (A.library.program n C j) := by
  apply compile_words (Fintype.card_fin 4096)
  · intro l i
    exact table_select A.frontCont n hc (g := fun j => A.library.Q j l i)
      (fun _ => machines_eff _)
  · intro i
    exact table_select (A.revCont i) n hc (g := fun j => A.library.R j i)
      (fun _ => machines_eff _)

end Address
end Effective

end ReaderRealPart

section RecordsPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Actual finite computation records for all translations -/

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

def record (f : ℕ → Code) (l j : ℕ) (b : Bool) (r : ℕ) :=
  raw (f l) ((2*j+1,b),r)
@[fun_prop] theorem record_pr {A : Type} [Primcodable A] {f : ℕ → Code} {l j r : A → ℕ}
    {b : A → Bool} (hf : Primrec f) (hl : Primrec l) (hj : Primrec j)
    (hb : Primrec b) (hr : Primrec r) : Primrec fun a => record f (l a) (j a) (b a) (r a) := by
  unfold record raw; fun_prop

def hit (f : ℕ → Code) (l j m : ℕ) (b : Bool) : Test :=
  (List.range (m+1)).flatMap fun r =>
    select (useOf (record f l j b r) ≤ m) (record f l j b r) []

def done (f : ℕ → Code) (l n m : ℕ) : Test :=
  every ((List.range n).map fun j => hit f l j m false ++ hit f l j m true)

def wordTest (f : ℕ → Code) (l n m : ℕ) (w : List Bool) : Test :=
  every ((List.range n).map fun j => hit f l j m (w.getD j false))

@[fun_prop] theorem hit_pr {A : Type} [Primcodable A] {f : ℕ → Code} {l j m : A → ℕ}
    {b : A → Bool} (hf : Primrec f) (hl : Primrec l) (hj : Primrec j)
    (hm : Primrec m) (hb : Primrec b) : Primrec fun a => hit f (l a) (j a) (m a) (b a) := by
  unfold hit; fun_prop

@[fun_prop] theorem done_pr {A : Type} [Primcodable A] {f : ℕ → Code} {l n m : A → ℕ}
    (hf : Primrec f) (hl : Primrec l) (hn : Primrec n) (hm : Primrec m) :
    Primrec fun a => done f (l a) (n a) (m a) := by unfold done; fun_prop

@[fun_prop] theorem wordTest_pr {A : Type} [Primcodable A] {f : ℕ → Code}
    {l n m : A → ℕ} {w : A → List Bool} (hf : Primrec f) (hl : Primrec l)
    (hn : Primrec n) (hm : Primrec m) (hw : Primrec w) :
    Primrec fun a => wordTest f (l a) (n a) (m a) (w a) := by unfold wordTest; fun_prop

@[simp] theorem yes_select {p : Prop} {u : Test} {z : O} :
    yes z (select p u []) ↔ p ∧ yes z u := by by_cases h : p <;> simp [h]

theorem hit_iff {f : ℕ → Code} {l j m : ℕ} {b : Bool} {z : O} :
    yes z (hit f l j m b) ↔
      ∃ r ≤ m, useOf (record f l j b r) ≤ m ∧ yes z (record f l j b r) := by
  simp only [hit,yes_flat,yes_select,List.mem_range,Nat.lt_succ_iff]

end Effective

end RecordsPart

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

section ValuesPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Exact rational arithmetic in observations -/

abbrev Ratio := ℕ × ℕ
def value (q : Ratio) := (q.1 : ℝ) / ((q.2:ℝ)+1)
def plus (q r : Ratio) : Ratio :=
  (q.1*(r.2+1)+r.1*(q.2+1), q.2*r.2+q.2+r.2)
def divided (q : Ratio) (n : ℕ) : Ratio := (q.1,(q.2+1)*n-1)

theorem plus_value (q r : Ratio) : value (plus q r) = value q + value r := by
  simp only [value,plus]
  push_cast
  rw [show (q.2:ℝ)*r.2+q.2+r.2+1 = (q.2+1:ℝ)*(r.2+1:ℝ) by ring]
  field_simp

theorem divided_value (q : Ratio) {n : ℕ} (hn : 0 < n) :
    value (divided q n) = value q / n := by
  have h : 1 ≤ (q.2+1)*n := Nat.mul_pos (Nat.succ_pos _) hn
  simp only [value,divided]
  rw [Nat.cast_sub h]
  push_cast
  rw [sub_add_cancel]
  field_simp

theorem lt_value (q r : Ratio) :
    q.1*(r.2+1) < r.1*(q.2+1) ↔ value q < value r := by
  rw [value,value,div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

def QVal {A : Type} [Primcodable A] (f : A → Tape → ℝ) :=
  ∃ g : A → Tape → Ratio, Tab g ∧ ∀ a x, value (g a x) = f a x

variable {A B : Type} [Primcodable A] [Primcodable B]
variable {f g : A → Tape → ℝ}

namespace QVal
theorem of_eq (hf : QVal f) (he : ∀ a x, f a x = g a x) : QVal g := by
  rw [show g = f from (funext fun a => funext (he a)).symm]; exact hf

theorem pre (hf : QVal f) {u : B → A} (hu : Primrec u) : QVal fun b => f (u b) := by
  obtain ⟨v,hv,h⟩ := hf
  exact ⟨_,hv.pre hu,fun b x => h _ _⟩

theorem rational (n m : ℕ) (hm : 0 < m) : QVal fun _ : A => fun _ => (n:ℝ)/m := by
  refine ⟨_,Tab.pure (Primrec.const ((n,m-1):Ratio)),?_⟩
  intro _ _
  simp only [value,Nat.cast_sub (show 1 ≤ m from hm),Nat.cast_one,sub_add_cancel]

theorem ofNat {m : A → ℕ} (hm : Primrec m) : QVal fun a _ => (m a : ℝ) :=
  ⟨_,Tab.pure (f := fun a => (m a,0)) (by fun_prop),fun a x => by simp [value]⟩

theorem div (hf : QVal f) {m : A → ℕ} (hm : Primrec m) (h : ∀ a, 0 < m a) :
    QVal fun a x => f a x / m a := by
  obtain ⟨u,hu,h'⟩ := hf
  refine ⟨_,hu.map₂ (Tab.pure hm) (h := fun q => divided q.1 q.2)
    (by unfold divided; fun_prop),fun a x => ?_⟩
  rw [divided_value _ (h a),h']

theorem lt (hf : QVal f) (hg : QVal g) : Query fun a x => f a x < g a x := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  apply ((hu.pair hv).query (r := fun q =>
    q.1.1 * (q.2.2+1) < q.2.1 * (q.1.2+1)) (by fun_prop)).iff
  intro a x
  simp only [lt_value,h,h']

theorem le (hf : QVal f) (hg : QVal g) : Query fun a x => f a x ≤ g a x :=
  (hg.lt hf).not.iff fun _ _ => not_lt

theorem digit {u : A → Tape → Bool} (hu : Tab u) :
    QVal fun a x => Bits.digit (u a x) := by
  refine ⟨_,hu.map (Primrec.dom_bool (fun b => ((if b then 1 else 0),0) : Bool → Ratio)),?_⟩
  intro a x
  cases h : u a x <;> simp [value,Bits.digit,h]

theorem sum {u : A × ℕ → Tape → ℝ} (hu : QVal u)
    {m : A → ℕ} (hm : Primrec m) : QVal fun a x =>
    ∑ i ∈ Finset.range (m a), u (a,i) x := by
  obtain ⟨v,hv,h⟩ := hu
  have pr : Primrec₂ plus := .mk (by unfold plus; fun_prop)
  refine ⟨_,hv.fold pr (0,0) hm,?_⟩
  intro a x
  have he : ∀ l : List ℕ, value (l.foldr (fun i w => plus (v (a,i) x) w) (0,0)) =
      (l.map (fun i => u (a,i) x)).sum := by
    intro l
    induction l with
    | nil => simp [value]
    | cons i l ih => rw [List.foldr_cons,plus_value,h,ih,List.map_cons,List.sum_cons]
  rw [he]
  simp only
  generalize m a = k
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]

end QVal

end Effective

end ValuesPart

section CountsPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Counting uniform finite and eventual votes -/
variable {A : Type} [Primcodable A] {m : A → ℕ} {p : A × ℕ → Tape → Prop}

def voters (m : A → ℕ) (p : A × ℕ → Tape → Prop) (a : A) (x : Tape) : Finset (Fin (m a)) :=
  Finset.univ.filter fun i => p (a,i) x

theorem Query.count (hp : Query p) (hm : Primrec m) :
    QVal fun a x => ((voters m p a x).card : ℝ) := by
  apply ((QVal.digit hp.tab).sum hm).of_eq
  intro a x
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Bits.digit,flag_true,Finset.sum_boole,voters]

theorem Search.quorum (hp : Search p) (hm : Primrec m) (k l : ℕ) (hl : 0 < l) :
    Search fun a x => (k:ℝ)/l*m a < ((voters m p a x).card:ℝ) := by
  obtain ⟨q,hq,hs⟩ := hp
  obtain ⟨u,hu,h⟩ := hq
  let r := fun b : (A × ℕ) × ℕ => through u (b.1.1,b.2) b.1.2
  let R := fun b : (A × ℕ) × ℕ => fun x => yes (given x) (r b)
  let N := fun b : A × ℕ => m b.1
  have hr : Query R := ⟨r,by unfold r; fun_prop,fun _ _ => Iff.rfl⟩
  have hN : Primrec N := hm.comp Primrec.fst
  have ht := (QVal.ofNat (m := fun b => k * N b) (by fun_prop)).div (Primrec.const l)
    (fun _ => hl)
  apply (ht.lt (hr.count hN)).search.ex.iff
  intro a x
  have eq : ∀ s, ((k*N (a,s):ℕ):ℝ)/l = (k:ℝ)/l*m a := by
    intro s
    unfold N
    push_cast
    ring
  simp only [eq]
  constructor
  · rintro ⟨s,hs'⟩
    apply hs'.trans_le
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    have hi' : yes (given x) (through u (a,i.val) s) := (Finset.mem_filter.mp hi).2
    obtain ⟨n,_,hn⟩ := yes_through.mp hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hs _ x).mp ((h _ _).mpr ⟨n,hn⟩)⟩
  · intro hgt
    have ind : ∀ i ∈ (voters m p a x).toList, ∃ n, yes (given x) (u ((a,i.val),n)) :=
      fun i hi => (h _ _).mp ((hs _ _).mpr (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2)
    obtain ⟨s,hs'⟩ := bound_list ind
    refine ⟨s,hgt.trans_le (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes_through.mpr (hs' i
      (Finset.mem_toList.mpr hi))⟩

end Effective

end CountsPart

section ListingPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Uniform enumeration and the diagonal jump -/

def CE (W : Tape → Tape) := Search fun j x => W x j = true

def jump (x : Tape) (j : ℕ) := flag (accepts (parse Code j) j (given x))

theorem jump_ce : CE jump :=
  ⟨_,accept_pos (parse_pr Code) Primrec.id,fun _ _ => (flag_true _).symm⟩

structure Listing where
  tests : ℕ × ℕ → Test
  pr : Primrec tests

namespace Listing
variable (U : Listing)
def answer (x : Tape) (j : ℕ) := flag (∃ s, yes (given x) (U.tests (j,s)))

def stageTest (j t : ℕ) := select (j < t) (through U.tests j t) []

@[fun_prop] theorem stageTest_pr {A : Type} [Primcodable A] {f g : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => U.stageTest (f a) (g a) := by
  have := U.pr
  unfold stageTest
  fun_prop

theorem stage_iff (x : Tape) (j t : ℕ) :
    yes (given x) (U.stageTest j t) ↔ j < t ∧ ∃ n ≤ t, yes (given x) (U.tests (j,n)) := by
  rw [stageTest,yes_select,yes_through]

theorem rises (x : Tape) (j : ℕ) {s t : ℕ} (h : s ≤ t)
    (hs : yes (given x) (U.stageTest j s)) : yes (given x) (U.stageTest j t) := by
  obtain ⟨hl,n,hn,h'⟩ := (U.stage_iff x j s).mp hs
  exact (U.stage_iff x j t).mpr ⟨hl.trans_le h,n,hn.trans h,h'⟩

theorem answer_iff (x : Tape) (j : ℕ) :
    U.answer x j = true ↔ ∃ t, yes (given x) (U.stageTest j t) := by
  rw [answer,flag_true]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨j+s+1,(U.stage_iff _ _ _).mpr ⟨by omega,s,by omega,hs⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨_,s,_,hs⟩ := (U.stage_iff _ _ _).mp ht
    exact ⟨s,hs⟩
end Listing

theorem CE.list {W : Tape → Tape} (h : CE W) : ∃ U : Listing, U.answer = W := by
  obtain ⟨p,⟨u,hu,h⟩,he⟩ := h
  refine ⟨⟨u,hu⟩,?_⟩
  funext x j
  change flag (∃ s, yes (given x) (u (j,s))) = W x j
  rw [← h,he]
  cases hw : W x j <;> simp [hw]

end Effective

end ListingPart

section TestCodesPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Uniform descriptions of agreement and late-bit tests -/

theorem yes_rewrite {y z : O} {u : Test} {f : Atom → Test}
    (h : ∀ a, yes z (f a) ↔ y a.1 = some a.2) :
    yes z (substitute u f) ↔ yes y u := by
  simp only [yes_sub,h]
  rfl

def evens (x : Tape) := fun i => x (2*i)
def odds (x : Tape) := fun i => x (2*i+1)
def evenPart (u : Test) := substitute u (fun a => lit (2*a.1,a.2))

@[fun_prop] theorem evenPart_pr : Primrec evenPart := by unfold evenPart; fun_prop

theorem even_yes (u : Test) (x : Tape) : yes (given x) (evenPart u) ↔ yes (given (evens x)) u :=
  yes_rewrite fun _ => yes_lit

theorem Query.even {B : Type} [Primcodable B] {p : B → Tape → Prop}
    (hp : Query p) : Query fun a x => p a (evens x) := by
  obtain ⟨u,hu,h⟩ := hp
  exact ⟨fun a => evenPart (u a),by fun_prop,fun a x => (even_yes _ _).trans (h a _)⟩

def position (j : ℕ) (b : Bool) := lit (2*j+1,b)

namespace Listing
variable (U : Listing)

def agreeTest (N s : ℕ) := every ((List.range N).map fun j =>
  both (position j true) (evenPart (U.stageTest j s)) ++
  both (position j false) (negative (evenPart (U.stageTest j s))))

def lateTest (N s : ℕ) := (List.range N).flatMap fun j =>
  both (position j true) (negative (evenPart (U.stageTest j s)))

@[fun_prop] theorem agreeTest_pr {B : Type} [Primcodable B] {n s : B → ℕ}
    (hn : Primrec n) (hs : Primrec s) : Primrec fun b => U.agreeTest (n b) (s b) := by
  unfold agreeTest position; fun_prop
@[fun_prop] theorem lateTest_pr {B : Type} [Primcodable B] {n s : B → ℕ}
    (hn : Primrec n) (hs : Primrec s) : Primrec fun b => U.lateTest (n b) (s b) := by
  unfold lateTest position; fun_prop

end Listing

end Effective

end TestCodesPart

section SourceVotePart
namespace Effective
open Nat.Partrec Encodable

/-! ## Computing a bounded prefix vote with the original input alone -/
namespace Listing
variable (U : Listing)

def guess (s : ℕ) (a : Atom) := select (a.1 % 2 = 0) (lit (a.1 / 2,a.2))
  (cond a.2 (U.stageTest (a.1/2) s) (negative (U.stageTest (a.1/2) s)))

@[fun_prop] theorem guess_pr {B : Type} [Primcodable B] {s : B → ℕ} {a : B → Atom}
    (hs : Primrec s) (ha : Primrec a) : Primrec fun b => U.guess (s b) (a b) := by
  unfold guess; fun_prop

theorem guess_iff (s : ℕ) (a : Atom) (x : Tape) :
    yes (given x) (U.guess s a) ↔
    given (join x (fun j => flag (yes (given x) (U.stageTest j s)))) a.1 = some a.2 := by
  by_cases h : a.1 % 2 = 0
  · rw [guess,select_pos h,yes_lit]
    simp [given,join,h]
  · rw [guess,select_neg h]
    cases he : a.2 <;> simp [given,join,h,he,total_negative]

end Listing
namespace Address
variable {c : Grid.Code} (A : Address c) (U : Listing) {w : ℕ → Code} {D : ℕ → O → O}
  (hw : Primrec w) (hc : ∀ i, represents (w i) (D i))
  {B : Type} [Primcodable B]

def src (i : ℕ) (x : Grid.X) : Grid.X := Bits.move (Grid.first (Grid.turn c i)) x

def swapped (i : ℕ) (u : Test) :=
  substitute u fun a => lit (A.key.symm (Grid.first (Grid.turn c i) (A.key a.1)),a.2)

@[fun_prop] theorem swapped_pr {i : B → ℕ} {u : B → Test}
    (hi : Primrec i) (hu : Primrec u) : Primrec fun b => A.swapped (i b) (u b) := by
  unfold swapped
  apply substitute_pr hu
  apply lit_pr.comp
  apply Primrec.pair _ (by fun_prop)
  exact A.shift.comp (g := fun b : B × Atom => (i b.1,b.2.1)) (by fun_prop)

theorem swapped_iff (i : ℕ) (u : Test) (x : Tape) :
    yes (given x) (A.swapped i u) ↔
      yes (given (A.tape (src (c := c) i (A.array x)))) u :=
  yes_rewrite fun _ => yes_lit

end Address
end Effective
end SourceVotePart

section DegreesPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Turing degrees, joins and reindexings -/
def sameDegree (x y : Tape) := reducible x y ∧ reducible y x
def strictlyBelow (x y : Tape) := reducible x y ∧ ¬ reducible y x
def degreeInvariant (W : Tape → Tape) :=
  ∀ x y, sameDegree x y → sameDegree (W x) (W y)
def augmented (W : Tape → Tape) (x : Tape) := join x (W x)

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

theorem degreeInvariant.aug {W : Tape → Tape} (h : degreeInvariant W) :
    degreeInvariant (augmented W) :=
  fun x y hxy => hxy.merge (h x y hxy)

namespace Address
variable {c : Grid.Code} (A : Address c)
open Grid

theorem move_reduces (x : Grid.X) (g : Equiv.Perm Grid.Index)
    (hg : Primrec fun j => A.key.symm (g (A.key j))) :
    reducible (A.tape (Bits.move g x)) (A.tape x) := by
  have he : A.tape x ∘ (fun j => A.key.symm (g (A.key j))) =
      A.tape (Bits.move g x) := by
    funext i
    simp [Function.comp,tape,Bits.move]
  simpa only [he] using reducible.reindex (A.tape x) hg

def inverseLetter : Letter → Letter
  | .up => .down
  | .down => .up
  | .stay => .stay
  | .swap => .swap

theorem left_back (c : Grid.Code) (l : Letter) (x : Grid.X) :
    T c (inverseLetter l) (T c l x) = x := by
  funext j
  change x (letter c l (letter c (inverseLetter l) j.1),j.2) = x j
  cases l with
  | stay => rfl
  | up => simp [inverseLetter,letter,step_apply]
  | down => simp [inverseLetter,letter,step_apply]
  | swap => simp [inverseLetter,letter,turn_twice]

theorem child_back (c : Grid.Code) (i : Fin 4096) (x : Grid.X) :
    S c i (S c i x) = x := by
  funext j
  change x (j.1,turn c i (turn c i j.2.1),j.2.2) = x j
  rw [turn_twice]

theorem same_left (l : Letter) (x : Grid.X) :
    sameDegree (A.tape x) (A.tape (T c l x)) := by
  have h : ∀ (l : Letter) x, reducible (A.tape (T c l x)) (A.tape x) :=
    fun l x => A.move_reduces x (first (letter c l)) (A.left l)
  exact ⟨by simpa only [left_back] using h (inverseLetter l) (T c l x),h l x⟩

theorem same_child (i : Fin 4096) (x : Grid.X) :
    sameDegree (A.tape x) (A.tape (S c i x)) := by
  have h : ∀ x, reducible (A.tape (S c i x)) (A.tape x) :=
    fun x => A.move_reduces x (second (turn c i)) (A.child i)
  exact ⟨by simpa only [child_back] using h (S c i x),h x⟩

theorem invariant {W : Tape → Tape} (h : degreeInvariant (augmented W)) :
    A.library.invariant (W ∘ A.tape) := by
  constructor
  · intro x s i
    exact machines_exist (h _ _ ((A.same_left s x).trans (A.same_child i _))).2
  · intro x i
    exact machines_exist (h _ _ (A.same_child i x)).1

end Address

end Effective

end DegreesPart

section JumpPart
namespace Effective
open Nat.Partrec Encodable

/-! ## Completeness and strictness of the diagonal jump -/

theorem CE.complete {W : Tape → Tape} (h : CE W) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x j, W x j = jump x (f j) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨f,hf,hh⟩ := (hp.pre (show Primrec (@Prod.fst ℕ ℕ) from Primrec.fst)).compile
  refine ⟨fun j => encode (f j),by fun_prop,?_⟩
  intro x j
  rw [jump,parse_enc,hh,he]
  cases hj : W x j <;> simp [hj]

theorem CE.le_jump {W : Tape → Tape} (h : CE W) (x : Tape) : reducible (W x) (jump x) := by
  obtain ⟨f,hf,he⟩ := h.complete
  have ht : W x = jump x ∘ f := funext (he x)
  rw [ht]
  exact reducible.reindex _ hf

theorem jump_strict (x : Tape) : strictlyBelow x (jump x) := by
  have hi : CE id := by
    have hp : Positive fun i : ℕ => fun z : O => z i = some true :=
      (pos_test (u := fun i : ℕ => lit (i,true)) (by fun_prop)).iff (fun _ _ => yes_lit)
    exact ⟨_,hp,fun _ _ => Option.some.injEq _ _ |> iff_of_eq⟩
  refine ⟨hi.le_jump x,?_⟩
  rintro ⟨F,hF,hx⟩
  obtain ⟨c,hc⟩ := (Positive.pre hF (f := fun j : ℕ => (j,false)) (by fun_prop)).uniform
  let j := encode c
  have h : jump x j = true ↔ jump x j = false := by
    apply Iff.trans (flag_true _)
    rw [show parse Code j = c from parse_enc _,hc,hx]
    exact Option.some.injEq _ _ |> iff_of_eq
  cases he : jump x j <;> simp [he] at h

end Effective

end JumpPart

section NumberedPart
namespace Effective
open Nat.Partrec Encodable

/-! ## A primitive-recursive numbering of all bit positions -/
namespace Coordinates
open Grid
abbrev row := Equiv.intEquivNat
@[simp] theorem row_nat (n : ℕ) : row (n:ℤ) = 2*n := rfl
@[simp] theorem row_neg (n : ℕ) : row (Int.negSucc n) = 2*n+1 := rfl
@[simp] theorem row_zero : row 0 = 0 := rfl

theorem row_nonzero {z : ℤ} (h : z ≠ 0) : row z ≠ 0 :=
  fun e => h (row.injective (e.trans row_zero.symm))

def fromPos : ℕ ≃ {i : ℤ // i ≠ 0} where
  toFun n := ⟨row.symm (n+1),by
    intro h
    have he := congrArg row h
    rw [row.apply_symm_apply,row_zero] at he
    omega⟩
  invFun z := row z.1 - 1
  left_inv n := by simp
  right_inv z := by
    apply Subtype.ext
    change row.symm (row z.val - 1+1) = z.val
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (row_nonzero z.property))]
    exact row.symm_apply_apply _

def code : Grid.Code := Nat.pairEquiv.symm.trans (fromPos.prodCongr (Equiv.refl _))

def plus (i : ℕ) := select (i%2 = 0) (i/2) 0
def minus (i : ℕ) := select (i%2 = 0) 0 (i/2+1)
def diff (a b : ℕ) := select (b ≤ a) (2*(a-b)) (2*(b-a)-1)
@[fun_prop] theorem plus_pr : Primrec plus := by unfold plus; fun_prop
@[fun_prop] theorem minus_pr : Primrec minus := by unfold minus; fun_prop
@[fun_prop] theorem diff_pr {B : Type} [Primcodable B] {a b : B → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec fun x => diff (a x) (b x) := by
  unfold diff; fun_prop

theorem repr (z : ℤ) : (plus (row z) : ℤ) - (minus (row z) : ℤ) = z := by
  cases z with
  | ofNat n =>
    change (plus (2*n) : ℤ) - (minus (2*n) : ℤ) = (n:ℤ)
    rw [plus,minus,select_pos (by omega),select_pos (by omega)]
    omega
  | negSucc n =>
    rw [row_neg,plus,minus,select_neg (by omega),select_neg (by omega)]
    omega

theorem diff_eq (a b : ℕ) : row ((a:ℤ)-b) = diff a b := by
  generalize he : (a:ℤ)-b = z
  cases z with
  | ofNat n =>
    change (a:ℤ) - b = (n:ℤ) at he
    change 2*n = _
    rw [diff,select_pos (by omega)]
    omega
  | negSucc n =>
    rw [row_neg,diff,select_neg (by omega)]
    omega

def tr := row.prodCongr (Equiv.refl ℕ)
def forward (n : ℕ) (t : ℕ × ℕ) := (diff (plus t.1 + n) (minus t.1),t.2)
def backward (n : ℕ) (t : ℕ × ℕ) := (diff (plus t.1) (minus t.1 + n),t.2)
def swap0 (t : ℕ × ℕ) :=
  select (t.1 = 0) ((Nat.unpair t.2).1+1,(Nat.unpair t.2).2) (0,Nat.pair (t.1-1) t.2)
def twist (n : ℕ) (t : ℕ × ℕ) := forward n (swap0 (backward n t))

variable {B : Type} [Primcodable B] {n : B → ℕ} {t : B → ℕ × ℕ}
@[fun_prop] theorem forward_pr (hn : Primrec n) (ht : Primrec t) :
    Primrec fun b => forward (n b) (t b) := by unfold forward; fun_prop
@[fun_prop] theorem backward_pr (hn : Primrec n) (ht : Primrec t) :
    Primrec fun b => backward (n b) (t b) := by unfold backward; fun_prop
@[fun_prop] theorem swap0_pr : Primrec swap0 := by unfold swap0; fun_prop
@[fun_prop] theorem twist_pr (hn : Primrec n) (ht : Primrec t) :
    Primrec fun b => twist (n b) (t b) := by unfold twist; fun_prop

theorem tr_step (n : ℕ) (x : Track) : tr (step n x) = forward n (tr x) := by
  change (row (x.1+n),x.2) = (diff (plus (row x.1)+n) (minus (row x.1)),x.2)
  rw [← diff_eq]
  have := repr x.1
  congr 2
  omega

theorem tr_back (n : ℕ) (x : Track) : tr (step (-(n:ℤ)) x) = backward n (tr x) := by
  change (row (x.1+ -(n:ℤ)),x.2) = (diff (plus (row x.1)) (minus (row x.1)+n),x.2)
  rw [← diff_eq]
  have := repr x.1
  congr 2
  omega

theorem tr_exchange (x : Track) : tr (exchange code x) = swap0 (tr x) := by
  by_cases h : x.1 = 0
  · rw [exchange,dif_pos h,swap0,select_pos (show (tr x).1 = 0 by change row x.1 = 0; rw [h,row_zero])]
    change (row (row.symm ((Nat.unpair x.2).1+1)), (Nat.unpair x.2).2) =
      ((Nat.unpair x.2).1+1,(Nat.unpair x.2).2)
    rw [row.apply_symm_apply]
  · rw [exchange,dif_neg h,swap0,select_neg (show (tr x).1 ≠ 0 from row_nonzero h)]
    rfl

theorem tr_turn (n : ℕ) (x : Track) : tr (turn code n x) = twist n (tr x) := by
  rw [turn_apply,tr_step,tr_exchange,tr_back]; rfl

def serialize := tr.trans Nat.pairEquiv
def enc : Index ≃ ℕ :=
  (serialize.prodCongr ((serialize.prodCongr (Equiv.refl ℕ)).trans Nat.pairEquiv)).trans
    Nat.pairEquiv

def pos (u v : ℕ × ℕ) (k : ℕ) :=
  Nat.pair (Nat.pair u.1 u.2) (Nat.pair (Nat.pair v.1 v.2) k)
@[fun_prop] theorem pos_pr {u v : B → ℕ × ℕ} {k : B → ℕ}
    (hu : Primrec u) (hv : Primrec v) (hk : Primrec k) :
    Primrec fun b => pos (u b) (v b) (k b) := by unfold pos; fun_prop

def one (j : ℕ) := tr (enc.symm j).1
def two (j : ℕ) := tr (enc.symm j).2.1
def last (j : ℕ) := (enc.symm j).2.2

@[fun_prop] theorem one_pr : Primrec one := by
  have eq : one = fun j => Nat.unpair (Nat.unpair j).1 := by
    funext j
    change tr (tr.symm (Nat.unpair (Nat.unpair j).1)) = _
    rw [tr.apply_symm_apply]
  rw [eq]; fun_prop
@[fun_prop] theorem two_pr : Primrec two := by
  have eq : two = fun j => Nat.unpair (Nat.unpair (Nat.unpair j).2).1 := by
    funext j
    change tr (tr.symm (Nat.unpair (Nat.unpair (Nat.unpair j).2).1)) = _
    rw [tr.apply_symm_apply]
  rw [eq]; fun_prop
@[fun_prop] theorem last_pr : Primrec last := by
  change Primrec fun j => (Nat.unpair (Nat.unpair j).2).2
  fun_prop

theorem left_pr (l : Letter) : Primrec (fun j => tr (letter code l (enc.symm j).1)) := by
  cases l with
  | stay => exact one_pr
  | up =>
    change Primrec (fun j => tr (step ((1:ℕ):ℤ) (enc.symm j).1))
    simp_rw [tr_step]
    exact forward_pr (Primrec.const _) one_pr
  | down =>
    change Primrec (fun j => tr (step (-((1:ℕ):ℤ)) (enc.symm j).1))
    simp_rw [tr_back]
    exact backward_pr (Primrec.const _) one_pr
  | swap =>
    change Primrec (fun j => tr (turn code 0 (enc.symm j).1))
    simp_rw [tr_turn]
    exact twist_pr (Primrec.const _) one_pr

theorem enc_apply (x : Index) : enc x = pos (tr x.1) (tr x.2.1) x.2.2 := rfl
theorem enc_first (g : Equiv.Perm Track) (j : ℕ) :
    enc (first g (enc.symm j)) = pos (tr (g (enc.symm j).1)) (two j) (last j) := by
  rw [enc_apply]
  unfold two last
  generalize enc.symm j = x
  rfl
theorem enc_second (g : Equiv.Perm Track) (j : ℕ) :
    enc (second g (enc.symm j)) = pos (one j) (tr (g (enc.symm j).2.1)) (last j) := by
  rw [enc_apply]
  unfold one last
  generalize enc.symm j = x
  rfl

def address : Address code where
  key := enc.symm
  sample := by
    simp only [Equiv.symm_symm,enc_apply]
    change Primrec (fun a : ℕ × ℕ => pos (0,a.2) (0,0) a.1)
    fun_prop
  shift := by
    simp only [Equiv.symm_symm,enc_first,tr_turn]
    exact pos_pr (twist_pr Primrec.fst (one_pr.comp Primrec.snd))
      (two_pr.comp Primrec.snd) (last_pr.comp Primrec.snd)
  child i := by
    simp only [Equiv.symm_symm,enc_second,tr_turn]
    exact pos_pr one_pr (twist_pr (Primrec.const i) two_pr) last_pr
  left l := by
    simp only [Equiv.symm_symm,enc_first]
    exact pos_pr (left_pr l) two_pr last_pr

end Coordinates
end Effective

end NumberedPart

section ParityPart
namespace BoxProof
open Finset

/-! ## Finite-dimensional Brouwer via parity on a grid

A discrete form on the faces of a box is differentiated by summing forward
differences in the available directions, with coefficients modulo two. Two
successive differentials give zero. Starting from 1, we alternate multiplying
by a label function and taking this differential. On the top-dimensional
cells, the resulting sum is 1 by telescoping. A cell with nonzero value
has a change in every label.
-/
abbrev R := ZMod 2
variable {I : Type} [DecidableEq I]
abbrev P (I : Type) := I → ℕ

theorem twice (a : R) : a + a = 0 := by
  rw [← two_mul,show (2:R) = 0 by decide,zero_mul]

theorem cancel (S : Finset I) (f : I → I → R)
    (hs : ∀ i j, i ≠ j → f i j = f j i) : ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = 0 := by
  let X := S.sigma (fun i => S.erase i)
  have mem : ∀ p : Sigma (fun _ : I => I), p ∈ X ↔ p.1 ∈ S ∧ p.2 ≠ p.1 ∧ p.2 ∈ S := by
    intro p
    simp only [X,mem_sigma,mem_erase]
  let F := fun p : Sigma (fun _ : I => I) => f p.1 p.2
  change (∑ i ∈ S, ∑ j ∈ S.erase i, F ⟨i,j⟩) = 0
  rw [← sum_sigma]
  apply sum_involution (fun p _ => ⟨p.2,p.1⟩)
  · intro p hp
    exact (congrArg (F p + ·) (hs _ _ ((mem p).mp hp).2.1)).trans (twice _)
  · intro p hp _ he
    exact ((mem p).mp hp).2.1 (congrArg Sigma.fst he)
  · intros; rfl
  · intro p hp
    obtain ⟨hi,hne,hj⟩ := (mem p).mp hp
    exact (mem ⟨p.2,p.1⟩).mpr ⟨hj,hne.symm,hi⟩

def step (x : P I) (i : I) := Function.update x i (x i + 1)
theorem commute (x : P I) {i j : I} (h : i ≠ j) :
    step (step x i) j = step (step x j) i := by
  simp only [step,Function.update_of_ne h,Function.update_of_ne h.symm]
  exact Function.update_comm h _ _ _

abbrev Form (I : Type) := Finset I → P I → R

def d (a : Form I) (S : Finset I) (x : P I) : R :=
  ∑ i ∈ S, (a (S.erase i) (step x i) - a (S.erase i) x)

theorem dd (a : Form I) (S : Finset I) (x : P I) : d (d a) S x = 0 := by
  unfold d
  simp_rw [← sum_sub_distrib]
  apply cancel
  intro i j h
  rw [commute x h,erase_right_comm (s := S) (a := i) (b := j)]
  abel

def weight (f : I → P I → R) : List I → Form I
  | [] => fun _ _ => 1
  | i::l => d (fun T y => f i y * weight f l T y)

theorem closed (f : I → P I → R) (l : List I) (S : Finset I) (x : P I) :
    d (weight f l) S x = 0 := by
  cases l with
  | nil => simp [d,weight]
  | cons i l => rw [weight,dd]

def near (S : Finset I) (x y : P I) : Prop :=
  ∀ k, y k = x k ∨ (k ∈ S ∧ y k = x k+1)
variable {S : Finset I} {i : I} {x y : P I}

theorem near.refl (S : Finset I) (x : P I) : near S x x := fun _ => Or.inl rfl

theorem near.bigger (h : near (S.erase i) x y) : near S x y := by
  intro j
  rcases h j with h'|⟨h',h''⟩
  · exact Or.inl h'
  · exact Or.inr ⟨(mem_erase.mp h').2,h''⟩

theorem near.lower (h : near (S.erase i) (step x i) y) (hi : i ∈ S) : near S x y := by
  intro j
  by_cases he : j = i
  · subst j
    exact Or.inr ⟨hi,by simpa [step] using h i⟩
  · simpa only [step,Function.update_of_ne he,mem_erase,he,ne_eq,not_false_eq_true,
      true_and] using h j

theorem near.step_mem (x : P I) (hi : i ∈ S) : near S x (step x i) :=
  (near.refl _ _).lower hi

theorem vanish {l : List I} {f : I → P I → R} {b : R} (hi : i ∈ l)
    (hf : ∀ y, near S x y → f i y = b) : weight f l S x = 0 := by
  induction l generalizing S x with
  | nil => contradiction
  | cons j l ih =>
    rw [weight,d]
    rcases List.mem_cons.mp hi with rfl|hm
    · have he : b * d (weight f l) S x = 0 := by rw [closed,mul_zero]
      rw [← he,d,mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [hf _ (near.step_mem x hk),hf x (.refl _ _),mul_sub]
    · apply sum_eq_zero
      intro k hk
      have h₁ := ih (S := S.erase k) (x := x) hm (fun y hy => hf y hy.bigger)
      have h₂ := ih (S := S.erase k) (x := step x k) hm (fun y hy => hf y (hy.lower hk))
      rw [h₁,h₂,mul_zero,mul_zero,sub_zero]

end BoxProof

end ParityPart

section FacesPart
namespace BoxProof
open Finset

/-! ## Telescoping on a subdivided box -/
variable {I : Type} [DecidableEq I] [Fintype I]

def face (M : ℕ) (S : Finset I) : Finset (P I) :=
  Fintype.piFinset fun j => if j ∈ S then range M else {M}

variable {M : ℕ} {S : Finset I} {x y : P I} {i j : I}

theorem mem_face : x ∈ face M S ↔ ∀ j, if j ∈ S then x j < M else x j = M := by
  rw [face,Fintype.mem_piFinset]
  apply forall_congr'
  intro j
  by_cases h : j ∈ S <;> simp [h]

theorem fixed (hx : x ∈ face M (S.erase i)) : x i = M := by
  simpa using mem_face.mp hx i

theorem line_mem (hi : i ∈ S) (hx : x ∈ face M (S.erase i)) {t : ℕ} (ht : t < M) :
    Function.update x i t ∈ face M S := by
  apply mem_face.mpr
  intro j
  by_cases he : j = i
  · subst j; simp [hi,ht]
  · simpa [he] using mem_face.mp hx j

theorem face_mem (hx : x ∈ face M S) (i : I) :
    Function.update x i M ∈ face M (S.erase i) := by
  apply mem_face.mpr
  intro j
  by_cases he : j = i
  · subst j; simp
  · simpa [he] using mem_face.mp hx j

theorem lines (M : ℕ) (hi : i ∈ S) (f : P I → R) :
    ∑ x ∈ face M S, f x =
    ∑ x ∈ face M (S.erase i), ∑ n ∈ range M, f (Function.update x i n) := by
  let F := fun p : P I × ℕ => f (Function.update p.1 i p.2)
  have eq := sum_product (face M (S.erase i)) (range M) F
  refine Eq.trans ?_ eq
  apply sum_bij (fun x _ => (Function.update x i M,x i))
  · intro x hx
    exact mem_product.mpr ⟨face_mem hx i, mem_range.mpr (by simpa [hi] using mem_face.mp hx i)⟩
  · intro x hx y hy h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    funext j
    by_cases e : j = i
    · exact e.symm ▸ h₂
    · simpa [e] using congrFun h₁ j
  · rintro ⟨x,n⟩ h
    obtain ⟨hx,hn⟩ := mem_product.mp h
    have he : x i = M := fixed hx
    exact ⟨Function.update x i n,line_mem hi hx (mem_range.mp hn),
      by simp [Function.update_idem,← he]⟩
  · intro x hx; simp [F,Function.update_idem]

theorem telescope (M : ℕ) (hi : i ∈ S) (f : P I → R) :
    ∑ x ∈ face M S, (f (step x i) - f x) =
    ∑ x ∈ face M (S.erase i), (f x - f (Function.update x i 0)) := by
  rw [lines M hi]
  apply sum_congr rfl
  intro x hx
  have he : x i = M := fixed hx
  have h := sum_range_sub (fun t => f (Function.update x i t)) M
  simp only [step,Function.update_self,Function.update_idem]
  rw [h,show Function.update x i M = x by rw [← he,Function.update_eq_self]]

theorem boundary (M : ℕ) (S : Finset I) (a : Form I) :
    ∑ x ∈ face M S, d a S x =
    ∑ j ∈ S, ∑ x ∈ face M (S.erase j),
      (a (S.erase j) x - a (S.erase j) (Function.update x j 0)) := by
  unfold d
  rw [sum_comm]
  exact sum_congr rfl fun j hj => telescope M hj _

structure Ends (M : ℕ) (f : I → P I → R) : Prop where
  low : ∀ i x, x i = 0 → f i x = 0
  high : ∀ i x, x i = M → f i x = 1

variable {f : I → P I → R}

theorem vanish_side (h : Ends M f) {l : List I} (hi : i ∈ l)
    (hx : x i = 0 ∨ x i = M) : weight f l (S.erase i) x = 0 := by
  apply vanish (b := f i x) hi
  intro y hy
  have he : y i = x i := by simpa using hy i
  rcases hx with hz|hz
  · rw [h.low i x hz,h.low i y (he.trans hz)]
  · rw [h.high i x hz,h.high i y (he.trans hz)]

theorem total (h : Ends M f) (l : List I) (hd : l.Nodup) :
    ∑ x ∈ face M l.toFinset, weight f l l.toFinset x = 1 := by
  induction l with
  | nil =>
    have eq : face M (∅ : Finset I) = {fun _ => M} := by
      ext x; simp [mem_face,funext_iff]
    simp [eq,weight]
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hd
    let T := (i::l).toFinset
    have hi' : i ∈ T := by simp [T]
    have he : T.erase i = l.toFinset := by simp [T,hi]
    rw [weight,boundary,sum_eq_single_of_mem i hi']
    · rw [← ih hd,← he]
      apply sum_congr rfl
      intro x hx
      rw [h.high i x (fixed hx),h.low i _ (Function.update_self ..),one_mul,zero_mul,sub_zero]
    · intro j hj hne
      have hj' : j ∈ l := by simpa [T,hne] using hj
      apply sum_eq_zero
      intro x hx
      rw [vanish_side h hj' (S := T) (x := x) (.inr (fixed hx)),
        vanish_side h hj' (S := T) (x := Function.update x j 0) (.inl (Function.update_self ..)),
        mul_zero,mul_zero,sub_zero]

theorem variation (h : Ends M f) :
    ∃ x : P I, (∀ j, x j < M) ∧ ∀ i, ∃ y, near Finset.univ x y ∧ f i y ≠ f i x := by
  let l : List I := (Finset.univ : Finset I).toList
  have hall : ∀ i : I, i ∈ l := by simp [l]
  have he : l.toFinset = Finset.univ := by simp [l]
  have hs := total h l (Finset.nodup_toList _)
  rw [he] at hs
  have hex : ∃ x ∈ face M (Finset.univ : Finset I), weight f l Finset.univ x ≠ 0 := by
    by_contra! hn
    exact one_ne_zero (hs.symm.trans (sum_eq_zero hn))
  obtain ⟨x,hx,hw⟩ := hex
  refine ⟨x,fun j => by simpa using mem_face.mp hx j,?_⟩
  intro i
  by_contra! hn
  exact hw (vanish (hall i) hn)

end BoxProof

end FacesPart

section FixedPart
open Filter
open scoped Topology
namespace BoxProof
open Finset

/-! ## A zero of the displacement -/
variable {I : Type} [DecidableEq I] [Fintype I]

def node (m : ℕ) (x : P I) (i : I) : UnitInt :=
  ⟨min ((x i:ℝ)/((m:ℝ)+1)) 1, by constructor; positivity; exact min_le_right _ _⟩

variable (F : (I → UnitInt) → I → UnitInt)
def lab (m : ℕ) (i : I) (x : P I) : R :=
  if x i = 0 ∨ node m x i < F (node m x) i then 0 else 1

theorem zero_node {i : I} {x : P I} (m : ℕ) (hx : x i = 0) : (node m x i:ℝ) = 0 := by
  simp [node,hx]

theorem end_node {i : I} {x : P I} {m : ℕ} (hx : x i = m + 1) : (node m x i:ℝ) = 1 := by
  simp [node,hx,show (m:ℝ)+1 ≠ 0 by positivity]

theorem ends (m : ℕ) : Ends (m+1) (lab F m) where
  low i x hx := by simp [lab,hx]
  high i x hx := by
    have hn : ¬node m x i < F (node m x) i := by
      apply not_lt_of_ge
      change (F _ _:ℝ) ≤ (node m x i:ℝ)
      rw [end_node hx]
      exact (F _ _).property.2
    simp [lab,hx,hn]

theorem direction {i : I} {x : P I} {m : ℕ} (h : F (node m x) i < node m x i) :
    lab F m i x = 1 := by
  have hn : x i ≠ 0 := by
    intro he
    apply (not_lt_of_ge _ h)
    change (node m x i:ℝ) ≤ (F (node m x) i:ℝ)
    rw [zero_node m he]
    exact (F _ _).property.1
  exact if_neg (not_or.mpr ⟨hn,not_lt_of_ge h.le⟩)

theorem node_bounds {m : ℕ} {x y : P I} (hx : ∀ i, x i < m+1)
    (hy : near Finset.univ x y) (j : I) :
    (node m x j:ℝ) ≤ (node m y j:ℝ) ∧
    (node m y j:ℝ) ≤ (node m x j:ℝ) + 1/((m:ℝ)+1) := by
  have hpos : 0 < (m:ℝ)+1 := by positivity
  have hb : (x j:ℝ) / ((m:ℝ)+1) ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast (hx j).le
  rcases hy j with he|⟨_,he⟩
  · simp [node,he,hpos.le]
  · simp only [node,he,Nat.cast_add,Nat.cast_one,min_eq_left hb,add_div]
    exact ⟨le_min (le_add_of_nonneg_right (by positivity)) hb,min_le_left _ _⟩

theorem node_limit {x y : ℕ → P I} {p : I → UnitInt} {φ : ℕ → ℕ}
    (hx : ∀ m j, x m j < m+1) (hy : ∀ m, near Finset.univ (x m) (y m))
    (hφ : StrictMono φ)
    (hp : Tendsto (fun t => node (φ t) (x (φ t))) atTop (𝓝 p)) :
    Tendsto (fun t => node (φ t) (y (φ t))) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_subtype_rng.mpr
  have hj := tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hp j)
  have ht := hj.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hj ht
    (fun t => (node_bounds (hx (φ t)) (hy (φ t)) j).1)
    (fun t => (node_bounds (hx (φ t)) (hy (φ t)) j).2)

theorem finite_fixed (hc : Continuous F) : ∃ p, F p = p := by
  choose x hx h using fun m => variation (ends F m)
  obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq (fun m => node m (x m))
  refine ⟨p,?_⟩
  funext i
  choose y hy hne using fun m => h m i
  have hp' := node_limit hx hy hφ hp
  have ha := tendsto_pi_nhds.mp hp i
  have hb := tendsto_pi_nhds.mp hp' i
  have ha' := tendsto_pi_nhds.mp ((hc.tendsto p).comp hp) i
  have hb' := tendsto_pi_nhds.mp ((hc.tendsto p).comp hp') i
  rcases lt_trichotomy (F p i) (p i) with hlt|he|hgt
  · obtain ⟨t,hu,hv⟩ := ((ha'.eventually_lt ha hlt).and (hb'.eventually_lt hb hlt)).exists
    exact ((hne (φ t)) ((direction F hv).trans (direction F hu).symm)).elim
  · exact he
  · obtain ⟨t,hu,hv⟩ := ((ha.eventually_lt ha' hgt).and (hb.eventually_lt hb' hgt)).exists
    apply ((hne (φ t)) _).elim
    simp only [Function.comp_apply] at hu hv
    simp [lab,hu,hv]

theorem brouwer : finiteBrouwer := fun _ F hc => finite_fixed F hc

end BoxProof

end FixedPart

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

def Enumerates (W : Tape → Tape) :=
  ∃ p, Program p ∧ ∀ x j, W x j = true ↔ (p x j).Dom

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

theorem Enumerates.ce {W} (h : Enumerates W) : CE W := by
  obtain ⟨p,hp,he⟩ := h
  exact (Search.ex hp.graph).iff fun j x => Part.dom_iff_mem.symm.trans (he x j).symm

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

theorem ce_iff_program (W : Tape → Tape) : CE W ↔ Enumerates W := by
  refine ⟨?_,Enumerates.ce⟩
  rintro ⟨q,⟨u,hu,h⟩,he⟩
  exact ⟨waitFor u,wait_prog hu,fun x j => (he j x).symm.trans
    ((h j (given x)).trans wait_dom.symm)⟩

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

/-- A universal enumeration of c.e. operators. -/
def W (e : ℕ) (x : Tape) (j : ℕ) := flag (accepts (parse Code e) j (given x))

theorem universal : Enumerates (fun x n => W (Nat.unpair n).1 x (Nat.unpair n).2) := by
  rw [← ce_iff_program]
  have h := accept_pos (f := fun n => parse Code (Nat.unpair n).1)
    (g := fun n => (Nat.unpair n).2) (by fun_prop) (by fun_prop)
  exact ⟨_,h,fun _ _ => (flag_true _).symm⟩

theorem in_list (V : Tape → Tape) : Enumerates V ↔ ∃ e, W e = V := by
  rw [← ce_iff_program]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨c,hc⟩ := hp.uniform
    refine ⟨encode c,?_⟩
    funext x i
    rw [W,parse_enc,hc,h]
    cases hv : V x i <;> simp [hv]
  · rintro ⟨e,rfl⟩
    exact ⟨_,accept_pos (Primrec.const (parse Code e)) Primrec.id,
      fun _ _ => (flag_true _).symm⟩

theorem diagonal (x : Tape) (e : ℕ) : jump x e = W e x e := rfl

theorem complete {V : Tape → Tape} (h : Enumerates V) (x : Tape) :
    degree (V x) ≤ degree (jump x) := le_iff.mpr (h.ce.le_jump x)

theorem strict (x : Tape) : degree x < degree (jump x) :=
  lt_iff.mpr (jump_strict x)

end Oracle
end Effective

end TuringPart

section FourPart
namespace Effective
open MeasureTheory Set Filter TopologicalSpace

/-! ## It suffices to preserve four explicit permutations -/
namespace Four
open Grid
def axis : Bool → Equiv.Perm Track → Equiv.Perm Index
  | false => first
  | true => second

def gen : Bool → Letter
  | false => .down
  | true => .swap

variable {c : Grid.Code} (A : Address c)

def perm (b : Bool) (l : Letter) : Equiv.Perm ℕ :=
  A.key.trans ((axis b (letter c l)).trans A.key.symm)

theorem inv_letter (c : Grid.Code) (l : Letter) (v : Track) :
    letter c l (letter c (Address.inverseLetter l) v) = v := by
  cases l <;> simp [letter,Address.inverseLetter,step_apply,turn_twice]

theorem back (b : Bool) (l : Letter) :
    (perm A b l).symm = perm A b (Address.inverseLetter l) := by
  ext j
  apply (perm A b l).injective
  rw [Equiv.apply_symm_apply]
  have hh : ∀ v : Index, axis b (letter c l) (axis b (letter c (Address.inverseLetter l)) v) = v := by
    intro v
    cases b
    · change (letter c l (letter c (Address.inverseLetter l) v.1),v.2) = v
      rw [inv_letter]
    · change (v.1,letter c l (letter c (Address.inverseLetter l) v.2.1),v.2.2) = v
      rw [inv_letter]
  simp only [perm,Equiv.trans_apply,Equiv.apply_symm_apply,hh,Equiv.symm_apply_apply]

theorem tape_action (b : Bool) (l : Letter) (x : X) :
    A.tape x ∘ perm A b l = A.tape (Bits.move (axis b (letter c l)) x) := by
  funext j
  simp [Address.tape,perm,Bits.move]

variable {r : X → TuringDegree}

theorem gen_all (c : Grid.Code) (b : Bool)
    (h : ∀ z x, r x = r (Bits.move (axis b (letter c (gen z))) x)) :
    ∀ l x, r x = r (Bits.move (axis b (letter c l)) x) := by
  intro l x
  cases l with
  | stay => cases b <;> rfl
  | swap => exact h true x
  | down => exact h false x
  | up =>
    have he : Bits.move (axis b (letter c .down))
        (Bits.move (axis b (letter c .up)) x) = x := by
      funext j
      cases b
      · change x (step 1 (step (-1) j.1),j.2) = x j
        simp [step_apply]
      · change x (j.1,step 1 (step (-1) j.2.1),j.2.2) = x j
        simp [step_apply]
    exact (congrArg r he).symm.trans (h false _).symm

theorem turns (c : Grid.Code)
    (h : ∀ l x, r x = r (Bits.move (second (letter c l)) x)) :
    ∀ n x, r x = r (Bits.move (second (turn c n)) x) := by
  intro n
  induction n with
  | zero => exact h .swap
  | succ n ih =>
    intro x
    have he : Bits.move (second (letter c .down)) (Bits.move (second (turn c n))
        (Bits.move (second (letter c .up)) x)) =
        Bits.move (second (turn c (n+1))) x := by
      funext j
      change x (j.1,step 1 (turn c n (step (-1) j.2.1)),j.2.2) =
        x (j.1,turn c (n+1) j.2.1,j.2.2)
      rw [turn_shift]
    exact (h .up x).trans ((ih _).trans ((h .down _).trans (congrArg r he)))

theorem enough {V : Tape → Tape}
    (hi : ∀ b z x, Oracle.degree (augmented V x) =
      Oracle.degree (augmented V (x ∘ perm A b (gen z)))) :
    A.library.invariant (V ∘ A.tape) := by
  let f := fun x => Oracle.degree (augmented V (A.tape x))
  have hs : ∀ b l x, f x = f (Bits.move (axis b (letter c l)) x) := by
    intro b
    apply gen_all
    intro z x
    exact (hi b z (A.tape x)).trans
      (congrArg (fun t => Oracle.degree (augmented V t)) (tape_action A b _ _))
  have ht : ∀ l x, f x = f (T c l x) := hs false
  have hr : ∀ i x, f x = f (S c i x) := fun i x => turns c (hs true) i x
  constructor
  · intro x s i
    exact machines_exist (Oracle.eq_iff.mp ((ht s x).trans (hr i _))).2
  · intro x i
    exact machines_exist (Oracle.eq_iff.mp (hr i x)).1

open Coordinates

theorem perm_pr (b : Bool) (l : Letter) : Primrec (perm address b l) := by
  cases b
  · exact address.left l
  · change Primrec fun j => enc (second (letter code l) (enc.symm j))
    simp only [enc_second]
    apply pos_pr one_pr _ last_pr
    cases l with
    | stay => exact two_pr
    | up =>
      change Primrec (fun j => tr (step ((1:ℕ):ℤ) (enc.symm j).2.1))
      simp_rw [tr_step]
      exact forward_pr (Primrec.const _) two_pr
    | down =>
      change Primrec (fun j => tr (step (-((1:ℕ):ℤ)) (enc.symm j).2.1))
      simp_rw [tr_back]
      exact backward_pr (Primrec.const _) two_pr
    | swap =>
      change Primrec (fun j => tr (turn code 0 (enc.symm j).2.1))
      simp_rw [tr_turn]
      exact twist_pr (Primrec.const _) two_pr

end Four
end Effective

end FourPart

section DomainsPart
open scoped Computability
namespace Effective.Oracle

/-! ## An intrinsic version using only domains of functions recursive in x -/

def domain (p : ℕ →. ℕ) : Tape := fun n => flag (p n).Dom

theorem domain_index {x : Tape} {p : ℕ →. ℕ} (h : p ≤ᵀ oracle x) :
    ∃ j, W j x = domain p := by
  obtain ⟨P,hP,rfl⟩ := lift_reduction h
  obtain ⟨j,hj⟩ := (in_list (fun y => domain (P y))).mp
    ⟨P,hP,fun _ _ => flag_true _⟩
  exact ⟨j,congrFun hj x⟩

theorem index_domain (x : Tape) (j : ℕ) :
    ∃ p : ℕ →. ℕ, p ≤ᵀ oracle x ∧ W j x = domain p := by
  obtain ⟨P,hP,h⟩ := (in_list (W j)).mpr ⟨j,rfl⟩
  refine ⟨P x,hP.run x,?_⟩
  funext n
  rw [domain,← h]
  cases he : W j x n <;> simp [he]

theorem domain_complete {x : Tape} {p : ℕ →. ℕ} (h : p ≤ᵀ oracle x) :
    degree (domain p) ≤ degree (jump x) := by
  obtain ⟨j,hj⟩ := domain_index h
  rw [← hj]
  exact complete ((in_list (W j)).mpr ⟨j,rfl⟩) x

theorem via_domains {x y : Tape} :
    degree (jump x) ≤ degree y ↔
      ∀ p : ℕ →. ℕ, p ≤ᵀ oracle x → degree (domain p) ≤ degree y := by
  refine ⟨fun h _ hp => (domain_complete hp).trans h,?_⟩
  intro h
  obtain ⟨j,hj⟩ := (in_list jump).mp ((ce_iff_program jump).mp jump_ce)
  obtain ⟨p,hp,he⟩ := index_domain x j
  rw [← hj,he]
  exact h p hp

end Effective.Oracle

end DomainsPart
end SacksChecks
end
