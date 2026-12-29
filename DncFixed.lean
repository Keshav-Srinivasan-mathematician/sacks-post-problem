import DncTranslate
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

open Effective.Coordinates

/-! The parameter is fixed before the Borel function. In addition to
diagonal weights we give redundant addresses to clopen probabilities.
This saves a separate routine for evaluating probability polynomials. -/

def slot (i j : ℕ) := 2 * Nat.pair i j + 1
def weight (p : Cube) (e m : ℕ) := (p (slot (e+1) m) : ℝ)
def converges (Φ : Numbering) (e m : ℕ) := {x | m ∈ Φ.eval e x e}

theorem weight_nn (p : Cube) (e m : ℕ) : 0 ≤ weight p e m :=
  (p _).property.1

theorem mass_unit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ∈ UnitInt :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ s)).trans measureReal_univ_eq_one.le⟩

structure Majorant (Φ : Numbering) (B : Tape) (p : Cube) : Prop where
  base : ∀ k, (p (2*k) : ℝ) = Bits.digit (B k)
  clopen : ∀ u : Test, (p (slot 0 (encode u)) : ℝ) = (law p).real (event u)
  dominates : ∀ e m, (law p).real (converges Φ e m) ≤ weight p e m
  budget : ∀ e (s : Finset ℕ), ∑ m ∈ s, weight p e m ≤ 1

theorem fixed_parameter (Φ : Numbering) (B : Tape) : ∃ p, Majorant Φ B p := by
  obtain ⟨u,_,hu,hm⟩ := search_stages (Φ.search (e := @Prod.fst ℕ ℕ)
    Primrec.fst Primrec.fst Primrec.snd)
  let E := fun e m s => event (u ((e,m),s))
  have ec : ∀ e m s, IsClopen (E e m s) := fun _ _ _ => event_clopen _
  have em : ∀ e m, Monotone (E e m) := fun e m s t h x => hm _ x s t h
  have eu : ∀ e m, converges Φ e m = ⋃ s, E e m s := by
    intro e m
    ext x
    rw [converges,mem_setOf_eq,mem_iUnion]
    exact hu (e,m) x
  have ed : ∀ e s (F : Finset ℕ), (F : Set ℕ).PairwiseDisjoint (fun m => E e m s) := by
    intro e s F a _ b _ h
    refine Set.disjoint_left.mpr fun x ha hb => h ?_
    exact Part.mem_unique ((hu (e,a) x).mpr ⟨s,ha⟩) ((hu (e,b) x).mpr ⟨s,hb⟩)
  let R := fun (s a b : ℕ) => match a with
    | 0 => event (parse Test b)
    | e+1 => E e b s
  have cr : ∀ s a b, IsClopen (R s a b) := by
    intro s a b; cases a
    · exact event_clopen _
    · exact ec _ _ _
  let F := fun (s : ℕ) (q : Cube) (i : ℕ) =>
    if i % 2 = 0 then
      (⟨Bits.digit (B (i/2)),by cases B (i/2) <;> simp [Bits.digit]⟩ : UnitInt)
    else
      let v := Nat.unpair (i / 2)
      ⟨(law q).real (R s v.1 v.2),mass_unit _ _⟩
  have hc : ∀ s, Continuous (F s) := by
    intro s
    refine continuous_pi fun i => ?_
    by_cases hi : i % 2 = 0
    · simp only [F,if_pos hi]; exact continuous_const
    · simp only [F,if_neg hi]
      exact (law_cont (cr _ _ _)).subtype_mk _
  choose z hz using fun s => cube_fixed BoxProof.brouwer (hc s)
  obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq z
  have ht (i : ℕ) : Tendsto (fun n => (z (φ n) i : ℝ)) atTop (𝓝 (p i : ℝ)) :=
    tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hp i)
  have h₁ (s i : ℕ) : (z s i : ℝ) = (F s (z s) i : ℝ) :=
    congrArg Subtype.val (congrFun (hz s).symm i)
  have h₂ (s a b : ℕ) : (z s (slot a b) : ℝ) = (law (z s)).real (R s a b) := by
    rw [h₁]
    simp only [F,slot,if_neg (show ¬ (2*Nat.pair a b+1)%2 = 0 by omega),
      show (2*Nat.pair a b+1)/2 = Nat.pair a b by omega,Nat.unpair_pair]
  have h₃ (s e m : ℕ) : weight (z s) e m = (law (z s)).real (E e m s) := h₂ _ _ _
  refine ⟨p,?_,?_,?_,?_⟩
  · intro k
    apply tendsto_nhds_unique_of_eventuallyEq (ht _) tendsto_const_nhds
    apply Eventually.of_forall
    intro n
    change (z (φ n) (2*k) : ℝ) = Bits.digit (B k)
    rw [h₁]
    simp only [F,if_pos (show (2*k)%2 = 0 by omega),show 2*k/2 = k by omega]
  · intro v
    apply tendsto_nhds_unique_of_eventuallyEq (ht _) (((law_cont (event_clopen v)).tendsto p).comp hp)
    apply Eventually.of_forall
    intro n; simp only [Function.comp_apply,h₂,R,parse_enc]
  · intro e m
    rw [eu]
    apply le_of_tendsto (increasing_limit (μ := law p) (em e m))
    apply Eventually.of_forall
    intro t
    apply le_of_tendsto_of_tendsto (((law_cont (ec e m t)).tendsto p).comp hp) (ht _)
    apply (hφ.tendsto_atTop.eventually (eventually_ge_atTop t)).mono
    intro n hn
    change (law (z (φ n))).real (E e m t) ≤ weight (z (φ n)) e m
    rw [h₃]
    exact measureReal_mono (em e m hn)
  · intro e s
    apply le_of_tendsto (tendsto_finset_sum (f := fun m n => weight (z (φ n)) e m) s
      (fun m _ => ht _))
    apply Eventually.of_forall
    intro n
    simp only [h₃]
    rw [← measureReal_biUnion_finset (ed e (φ n) s)
      (fun b _ => (ec _ _ _).isOpen.measurableSet)]
    exact (mass_unit _ _).2

theorem Majorant.on_cone {Φ : Numbering} {B : Tape} {p : Cube} (h : Majorant Φ B p) :
    ∀ᵐ x ∂law p, degree B ≤ degree x := by
  let key : ℕ → Grid.Index := fun k => ((0,0),(0,0),2*k)
  have he : ∀ᵐ z ∂Grid.μ p, ∀ k, z (key k) = B k := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff,← measureReal_eq_zero_iff]
    let f := fun b : Bool => if b ≠ B k then (1:ℝ) else 0
    have hi : (∫ z, f (z (key k)) ∂Grid.μ p) =
        ∫ b, f b ∂Bits.coin (Grid.bias p (key k)) := by
      simpa [Grid.μ] using Bits.independent (Grid.bias p) {key k} (fun _ => f)
    have hm : MeasurableSet {z : Grid.X | ¬ z (key k) = B k} :=
      ((measurableSet_singleton (B k)).preimage (measurable_pi_apply (key k))).compl
    have hi' : (Grid.μ p).real {z | ¬ z (key k) = B k} = ∫ z, f (z (key k)) ∂Grid.μ p := by
      rw [← integral_indicator_one (show MeasurableSet {z : Grid.X | ¬ z (key k) = B k} from hm)]
      simp [Set.indicator,f]
    rw [hi',hi,Bits.coin_int]
    change (p (2*k):ℝ) * _ + (1 - (p (2*k):ℝ)) * _ = 0
    rw [h.base]
    cases hk : B k <;> simp [f,hk,Bits.digit]
  apply (ae_map_iff address.tapeCont.measurable.aemeasurable
    (measurable_le (measurable_const (a := B)) measurable_id)).mpr
  filter_upwards [he] with z hz
  let a := fun k => address.key.symm (key k)
  have ha : Primrec a := address.sample.comp (g := fun k => (2*k,0)) (by fun_prop)
  have heq : address.tape z ∘ a = B := by
    funext k; simpa only [Function.comp_apply,a,Address.tape,Equiv.apply_symm_apply] using hz k
  exact Oracle.le_iff.mpr (by simpa only [heq] using reducible.reindex (address.tape z) ha)

end FourDNC
end
