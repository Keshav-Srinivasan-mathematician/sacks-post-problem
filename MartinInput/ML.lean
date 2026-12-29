-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import OpenCodes

/-! # Randomness over a binary oracle

The presentation of basic opens is fixed for each space. Bounds or
constructions involving several such presentations are stated on a cone,
so that the translation tables are available at the base. No effectiveness
is presumed of an arbitrary topological basis.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace ML
open OpenCodes

def cost (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^n

theorem cost_pos (n) : 0 < cost n := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _

theorem cost_ne_top (n) : cost n ≠ ⊤ := by unfold cost; finiteness

theorem cost_zero : cost 0 = 1 := pow_zero _

theorem cost_add (n m) : cost (n+m) = cost n * cost m := pow_add _ _ _

theorem cost_mono : Antitone cost := by
  intro i j hij
  exact pow_le_pow_of_le_one (by positivity) (by norm_num : (2⁻¹ : ℝ≥0∞) ≤ 1) hij

theorem cost_lt (n) : cost (n+1) < 1 := by
  unfold cost
  exact pow_lt_one' (by norm_num) (by omega)

theorem cost_sum (n : ℕ) : (∑' i : ℕ, cost (n+1+i)) = cost n := by
  simp only [cost,pow_add,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two]
  rw [pow_one,inv_inv,mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),mul_one]

theorem cost_lim : Tendsto cost atTop (𝓝 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

variable {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] (μ : Measure Y)

/-- Section at a test level of a single oracle code. -/
def level (c : Tape) (n : ℕ) : Set Y := {y | (n,y) ∈ opened c}

/-- An oracle may supply any code below its Turing degree. -/
def Good (x : Tape) (y : Y) :=
  ∀ c, degree c ≤ degree x → (∀ n, μ (level c n) ≤ cost n) → ¬∀ n, y ∈ level c n

theorem mono {μ : Measure Y} {v w : Tape} {y : Y} (h : Good μ w y)
    (he : degree v ≤ degree w) : Good μ v y :=
  fun c hc => h c (hc.trans he)

theorem inv (μ : Measure Y) : Invariant (Good μ) := by
  intro x y e
  funext a
  exact propext ⟨fun h => mono h e.ge,fun h => mono h e.le⟩

def raw (i n : ℕ) : Set (Tape × Y) :=
  {p | (n,p.2) ∈ active (machines i (given p.1))}

omit [MeasurableSpace Y] in
theorem raw_open (i n) : IsOpen (raw i n : Set (Tape × Y)) :=
  (joint_machine i).preimage
    (show Continuous (fun p : Tape × Y => (p.1,n,p.2)) by fun_prop)

/-- A single open level covering all failures. -/
def universal (n : ℕ) : Set (Tape × Y) :=
  ⋃ i : ℕ, clip μ (cost (n+1+i)) (raw i (n+1+i))

theorem universal_open (n) : IsOpen (universal μ n) :=
  isOpen_iUnion fun _ => clip_open _ _ _ (raw_open _ _)

theorem universal_bound (n x) : μ {y | (x,y) ∈ universal μ n} ≤ cost n := by
  change μ (Prod.mk x ⁻¹' universal μ n) ≤ cost n
  rw [universal,preimage_iUnion,← cost_sum n]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => clip_bound _ _ _ x)

theorem good_of_miss {μ : Measure Y} {x : Tape} {y : Y} {n}
    (h : (x,y) ∉ universal μ n) : Good μ x y := by
  intro c hc hm hy
  obtain ⟨i,hi⟩ := machines_exist (le_iff.mp hc)
  apply h
  apply mem_iUnion.mpr
  refine ⟨i,clip_keep _ _ _ (raw_open _ _) ?_ ?_⟩
  · simpa only [raw,mem_setOf_eq,hi,level,opened] using hm (n+1+i)
  · simpa only [raw,mem_setOf_eq,hi,level,opened] using hy (n+1+i)

theorem test (U : ℕ → Set (Tape × Y)) (ho : ∀ n, IsOpen (U n))
    (hb : ∀ n x, μ {y | (x,y) ∈ U n} ≤ cost n) :
    Cone fun v => ∀ x, degree x ≤ degree v → ∀ y, Good μ v y → ¬ ∀ n, (x,y) ∈ U n := by
  let S : Set (Tape × ℕ × Y) := {p | (p.1,p.2.2) ∈ U p.2.1}
  have hs : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨x,n,y⟩ hy
    refine ⟨{p | p.2.1 = n} ∩ {p | (p.1,p.2.2) ∈ U n},?_,?_,rfl,hy⟩
    · exact fun p hp => by change _ ∈ U p.2.1; rw [hp.1]; exact hp.2
    · exact ((isOpen_discrete {n}).preimage (show Continuous
        (fun p : Tape × ℕ × Y => p.2.1) by fun_prop)).inter ((ho n).preimage (by fun_prop))
  apply (high_sections hs).mono
  intro v hv x hx y hy h
  obtain ⟨c,hc,he⟩ := hv x hx
  refine hy c hc (fun n => ?_) (fun n => ?_)
  · rw [level,he]; exact hb n x
  · rw [level,he]; exact h n

theorem universal_complete :
    Cone fun v => ∀ x, degree x ≤ degree v → ∀ y, Good μ v y →
      ∃ n, (x,y) ∉ universal μ n := by
  apply (test μ _ (universal_open μ) (universal_bound μ)).mono
  exact fun _ h x hx y hy => not_forall.mp (h x hx y hy)

theorem ae_good (x : Tape) : ∀ᵐ y ∂μ, Good μ x y := by
  rw [ae_iff,← nonpos_iff_eq_zero]
  apply ge_of_tendsto cost_lim
  filter_upwards with n
  apply le_trans _ (universal_bound μ n x)
  exact measure_mono (fun _ h => by_contra fun hn => h (good_of_miss hn))

theorem eventually_test (U : ℕ → Set (Tape × Y)) (ho : ∀ n, IsOpen (U n))
    (hb : ∀ n x, μ {y | (x,y) ∈ U n} ≤ cost n) :
    Cone fun v => ∀ x, degree x ≤ degree v → ∀ y, Good μ v y →
      ∀ᶠ n in atTop, (x,y) ∉ U n := by
  let V := fun n => ⋃ i : ℕ, U (n+1+i)
  have hv : ∀ n x, μ {y | (x,y) ∈ V n} ≤ cost n := by
    intro n x
    change μ (Prod.mk x ⁻¹' (⋃ i, U (n+1+i))) ≤ _
    rw [preimage_iUnion,← cost_sum n]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => hb _ _)
  apply (test μ V (fun n => isOpen_iUnion fun _ => ho _) hv).mono
  intro v h x hx y hy
  obtain ⟨n,hn⟩ := not_forall.mp (h x hx y hy)
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  exact fun h' => hn (mem_iUnion.mpr ⟨k-(n+1),by rwa [Nat.add_sub_of_le hk]⟩)

theorem avoids_null [μ.OuterRegular] {N : Set Y} (h : μ N = 0) :
    Cone fun x => ∀ y, Good μ x y → y ∉ N := by
  choose U hu ho hm using fun n => N.exists_isOpen_lt_of_lt
    (μ := μ) (cost n) (h.symm ▸ cost_pos n : μ N < cost n)
  apply (test μ (fun n => Prod.snd ⁻¹' U n) (fun n => (ho n).preimage continuous_snd)
    (fun n _ => (hm n).le)).mono
  exact fun v hv y hy hn => hv v le_rfl y hy fun n => hu n hn

theorem good_meas [OpensMeasurableSpace Y] [SFinite μ] :
    MeasurableSet {p : Tape × Y | Good μ p.1 p.2} := by
  have he : {p : Tape × Y | Good μ p.1 p.2} =
      (⋃ i : ℕ, ⋂ n : ℕ, {p : Tape × Y | μ (level (readTape i p.1) n) ≤ cost n ∧
        p.2 ∈ level (readTape i p.1) n})ᶜ := by
    ext p
    simp only [mem_setOf_eq,mem_compl_iff,mem_iUnion,mem_iInter]
    constructor
    · exact fun h ⟨i,hi⟩ => h _ (read_le i _) (fun n => (hi n).1) (fun n => (hi n).2)
    · intro h c hc hb ha
      obtain ⟨i,rfl⟩ := read_iff.mpr hc
      exact h ⟨i,fun n => ⟨hb n,ha n⟩⟩
  rw [he]
  apply MeasurableSet.compl
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun n => by
    have h : MeasurableSet {q : Tape × Y | q.2 ∈ level q.1 n} :=
      (joint_open (Y := ℕ × Y)).measurableSet.preimage
        (show Measurable (fun q : Tape × Y => (q.1,n,q.2)) by fun_prop)
    rw [setOf_and]
    exact (measurableSet_le ((measurable_measure_prodMk_left (ν := μ) h).comp
      ((read_meas i).comp measurable_fst)) measurable_const).inter
        (h.preimage (((read_meas i).comp measurable_fst).prodMk measurable_snd))

#print axioms good_of_miss
#print axioms eventually_test

end ML

end Martin
end
