-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import RefineOpen
import Van

/-! # Lexicographic minima in a compact space of bits

The indices are an arbitrary countable well-order. A finite set of bit
conditions on an initial segment only needs a witness up to its latest
index. Compactness then handles the limit stages. The membership test
for a minimum bit is closed in the parameter and in the earlier bits.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace Least
variable {I : Type} [LinearOrder I]

def Before (x y : Cube I) := ∃ i, (∀ j < i, x j = y j) ∧ x i = false ∧ y i = true

def Minimum (K : Set (Cube I)) (x : Cube I) := x ∈ K ∧ ∀ y ∈ K, ¬ Before y x

variable [WellFoundedLT I]

theorem before_or {x y : Cube I} (h : x ≠ y) : Before x y ∨ Before y x := by
  have hh : {i | x i ≠ y i}.Nonempty := by_contra fun hn =>
    h (funext fun i => by_contra fun he => hn ⟨i,he⟩)
  obtain ⟨i,hi,hm⟩ := wellFounded_lt.has_min _ hh
  have he : ∀ j < i, x j = y j := fun j hj => by_contra fun hn => hm j hn hj
  change x i ≠ y i at hi
  cases hx : x i <;> cases hy : y i
  · exact (hi (hx.trans hy.symm)).elim
  · exact Or.inl ⟨i,he,hx,hy⟩
  · exact Or.inr ⟨i,fun j hj => (he j hj).symm,hy,hx⟩
  · exact (hi (hx.trans hy.symm)).elim

theorem unique {x y : Cube I} {K} (hx : Minimum K x) (hy : Minimum K y) : x = y := by
  by_contra h
  exact (before_or h).elim (hy.2 x hx.1) (hx.2 y hy.1)

omit [WellFoundedLT I] in
theorem Minimum.restrict {x : Cube I} {K L} (hx : Minimum K x) (h : L ⊆ K) (h' : x ∈ L) :
    Minimum L x := ⟨h',fun z hz => hx.2 z (h hz)⟩

def pick (K : Set (Cube I)) : Cube I :=
  wellFounded_lt.fix (C := fun _ : I => Bool) (fun i rec =>
    flag (¬∃ y ∈ K, y i = false ∧ ∀ j, ∀ h : j < i, y j = rec j h))

theorem pick_bit (K : Set (Cube I)) (i) :
    pick K i = false ↔ ∃ y ∈ K, y i = false ∧ ∀ j < i, y j = pick K j := by
  unfold pick
  rw [WellFounded.fix_eq]
  simp [flag]

omit [WellFoundedLT I] in
theorem extend_prefix {K : Set (Cube I)} (hk : IsCompact K) (hn : K.Nonempty)
    (x : Cube I) (s : Set I)
    (hs : ∀ i ∈ s, ∃ y ∈ K, ∀ j ≤ i, y j = x j) :
    ∃ y ∈ K, ∀ j ∈ s, y j = x j := by
  let U := fun i : s => {y : Cube I | y i = x i}
  have hc : ∀ i, IsClosed (U i) := fun i => isClosed_eq (continuous_apply _) continuous_const
  have ht : ∀ u : Finset s, (K ∩ ⋂ i ∈ u, U i).Nonempty := by
    intro u
    by_cases hh : u.Nonempty
    · obtain ⟨m,hm,hmax⟩ := u.exists_max_image Subtype.val hh
      obtain ⟨y,hy,he⟩ := hs m m.property
      exact ⟨y,hy,mem_iInter₂.mpr fun i hi => he _ (hmax i hi)⟩
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hh] using hn
  obtain ⟨y,hy,hu⟩ := hk.inter_iInter_nonempty U hc ht
  exact ⟨y,hy,fun i hi => mem_iInter.mp hu ⟨i,hi⟩⟩

theorem pick_mem {K : Set (Cube I)} (hk : IsCompact K) (hn : K.Nonempty) : pick K ∈ K := by
  have ok : ∀ i, ∃ y ∈ K, ∀ j ≤ i, y j = pick K j := by
    intro i
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      by_cases h0 : pick K i = false
      · obtain ⟨y,hy,hi,he⟩ := (pick_bit K i).mp h0
        refine ⟨y,hy,fun j hj => ?_⟩
        rcases lt_or_eq_of_le hj with hl|rfl
        · exact he j hl
        · exact hi.trans h0.symm
      · obtain ⟨y,hy,he⟩ := extend_prefix hk hn (pick K) (Iio i) (fun j hj => ih j hj)
        refine ⟨y,hy,fun j hj => ?_⟩
        rcases lt_or_eq_of_le hj with hl|rfl
        · exact he j hl
        · have h1 : y j ≠ false := fun h => h0 ((pick_bit K j).mpr ⟨y,hy,h,he⟩)
          exact (Bool.eq_true_of_not_eq_false h1).trans (Bool.eq_true_of_not_eq_false h0).symm
  obtain ⟨y,hy,he⟩ := extend_prefix hk hn (pick K) univ (fun i _ => ok i)
  exact (show y = pick K from funext fun i => he i (mem_univ _)) ▸ hy

theorem minimum {K : Set (Cube I)} (hk : IsCompact K) (hn : K.Nonempty) : Minimum K (pick K) := by
  refine ⟨pick_mem hk hn,?_⟩
  rintro y hy ⟨i,h,hi,he⟩
  exact Bool.false_ne_true (((pick_bit K i).mpr ⟨y,hy,hi,h⟩).symm.trans he)

theorem eq_pick {x : Cube I} {K} (hk : IsCompact K) (hx : Minimum K x) : x = pick K :=
  unique hx (minimum hk ⟨_,hx.1⟩)

section
variable {X : Type} [TopologicalSpace X]

omit [WellFoundedLT I] in
theorem feasible_closed {K : Set (X × Cube I)} (hk : IsClosed K) (i : I) :
    IsClosed {p : X × Cube (Iio i) | ∃ y, (p.1,y) ∈ K ∧ y i = false ∧
      ∀ j : Iio i, y j = p.2 j} := by
  apply closed_exists (S := {q : (X × Cube (Iio i)) × Cube I |
    (q.1.1,q.2) ∈ K ∧ q.2 i = false ∧ ∀ j : Iio i, q.2 j = q.1.2 j})
  rw [setOf_and,setOf_and,setOf_forall]
  exact (hk.preimage (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)))

theorem pick_meas [Countable I] [MeasurableSpace X] [BorelSpace X]
    {K : Set (X × Cube I)} (hk : IsClosed K) :
    Measurable (fun x => pick {y | (x,y) ∈ K}) := by
  let f := fun x => pick {y | (x,y) ∈ K}
  apply measurable_pi_lambda
  intro i
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    let g := fun x (j : Iio i) => f x j
    have hg : Measurable g := measurable_pi_lambda _ fun j => ih j j.property
    have h : MeasurableSet {x | f x i = false} := by
      have h0 := (feasible_closed hk i).measurableSet.preimage (measurable_id.prodMk hg)
      convert h0 using 1
      ext x
      simp only [mem_setOf_eq,mem_preimage,id_eq,f,pick_bit,g]
      simp
    apply measurable_to_bool
    convert h.compl using 1
    ext x
    simp [f]
end

#print axioms pick_meas
#print axioms minimum

end Least

end Martin
end
