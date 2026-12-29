-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import ML
import Mathlib.Topology.ClopenBox

/-! # Clopen approximations and disjoint refinements -/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]

theorem clopen_enum (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] :
    ∃ f : ℕ → Clopens X, Function.Surjective f := by
  letI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  exact exists_surjective_nat _

theorem clopen_approx {S : Set X} (hs : IsOpen S) :
    ∃ u : ℕ → Set X, (∀ n, IsClopen (u n)) ∧ Monotone u ∧ ⋃ n, u n = S := by
  obtain ⟨f,hf⟩ := clopen_enum X
  let v := fun i => if (f i : Set X) ⊆ S then (f i : Set X) else ∅
  have hc : ∀ i, IsClopen (v i) := by
    intro i
    unfold v
    split
    · exact (f i).isClopen
    · exact isClopen_empty
  refine ⟨fun n => ⋃ i ∈ Iio n, v i,fun n =>
    (finite_Iio n).isClopen_biUnion (fun i _ => hc i),?_,?_⟩
  · intro i j hij
    exact biUnion_mono (Iio_subset_Iio hij) (fun _ _ => Subset.rfl)
  · apply Subset.antisymm
    · apply iUnion_subset
      intro n
      apply iUnion₂_subset
      intro i _
      unfold v
      split
      · assumption
      · exact empty_subset _
    · intro x hx
      obtain ⟨W,⟨hw,hc⟩,hsub⟩ := (nhds_basis_clopen x).mem_iff.mp (hs.mem_nhds hx)
      obtain ⟨i,hi⟩ := hf ⟨W,hc⟩
      refine mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨i,by simp,?_⟩⟩
      change W ⊆ S at hsub
      simp only [v,hi,Clopens.coe_mk,if_pos hsub]
      exact hw

/-- Even an uncountable family of opens has pairwise disjoint open
subsets with the same union. Empty members are allowed. -/
theorem disjoint_refine {I : Type*} (S : I → Set X) (ho : ∀ i, IsOpen (S i)) :
    ∃ D : I → Set X, (∀ i, IsOpen (D i)) ∧ (∀ i, D i ⊆ S i) ∧
      (∀ ⦃i j x⦄, x ∈ D i → x ∈ D j → i = j) ∧ (∀ x, (∃ i, x ∈ S i) → ∃ i, x ∈ D i) := by
  obtain ⟨f,hf⟩ := clopen_enum X
  let R := fun n i => (f n : Set X) ⊆ S i
  let P := fun n => ∃ i, R n i
  let v := fun n => if P n then (f n : Set X) else ∅
  have hv : ∀ n, IsClopen (v n) := fun n => by
    unfold v
    split
    · exact (f n).isClopen
    · exact isClopen_empty
  let d := fun n => v n \ ⋃ i ∈ Iio n, v i
  let D := fun i => ⋃ n : ℕ, ⋃ h : P n, ⋃ _ : h.choose = i, d n
  have hd : ∀ i x, x ∈ D i ↔ ∃ n, ∃ h : P n, h.choose = i ∧ x ∈ d n := by
    intro i x
    simp [D]
  refine ⟨D,?_,?_,?_,?_⟩
  · exact fun _ => isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      (hv n).isOpen.sdiff ((finite_Iio n).isClosed_biUnion (fun i _ => (hv i).isClosed))
  · intro i x hx
    obtain ⟨n,h,rfl,hn⟩ := (hd i x).mp hx
    exact h.choose_spec (by simpa only [v,if_pos h] using hn.1)
  · intro i j x hx hy
    obtain ⟨n,h,rfl,hn⟩ := (hd i x).mp hx
    obtain ⟨m,g,rfl,hm⟩ := (hd j x).mp hy
    rcases lt_trichotomy n m with hl|rfl|hl
    · exact (hm.2 (mem_iUnion₂.mpr ⟨n,hl,hn.1⟩)).elim
    · rfl
    · exact (hn.2 (mem_iUnion₂.mpr ⟨m,hl,hm.1⟩)).elim
  · rintro x ⟨i,hx⟩
    obtain ⟨W,⟨hw,hc⟩,hsub⟩ := (nhds_basis_clopen x).mem_iff.mp ((ho i).mem_nhds hx)
    obtain ⟨n,hn⟩ := hf ⟨W,hc⟩
    have hp : P n := ⟨i,by unfold R; rw [hn]; exact hsub⟩
    have he : ∃ n, x ∈ v n := ⟨n,by rw [show v n = W by simp [v,hp,hn]]; exact hw⟩
    have hm := Nat.find_spec he
    have h : P (Nat.find he) := by
      by_contra hh
      have hv0 : v (Nat.find he) = ∅ := if_neg hh
      rw [hv0] at hm
      exact hm
    refine ⟨h.choose,(hd _ _).mpr ⟨_,h,rfl,hm,?_⟩⟩
    intro hh
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hh
    exact Nat.find_min he hj hj'

end


theorem open_forall {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {S : Set (X × Y)} (ho : IsOpen S) : IsOpen {x | ∀ y : Y, (x,y) ∈ S} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have h : {x} ×ˢ (univ : Set Y) ⊆ S := by
    rintro ⟨x',y⟩ ⟨hx',_⟩
    change x' = x at hx'
    subst x'
    exact hx y
  obtain ⟨u,v,hu,_,hx',hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ ho h
  exact ⟨u,fun z hz y => hsub ⟨hz,hv (mem_univ _)⟩,hu,hx' rfl⟩

theorem closed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {S : Set (X × Y)} (hc : IsClosed S) : IsClosed {x | ∃ y : Y, (x,y) ∈ S} := by
  have h := (open_forall hc.isOpen_compl).isClosed_compl
  simpa only [mem_compl_iff,compl_setOf,not_forall,not_not] using h

namespace ML

variable {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] (μ : Measure Y)

omit [SecondCountableTopology Y] in
/-- For every null compact section, build an open cover at the desired
level. Disjoint refinement in the oracle prevents any budget overrun. -/
theorem cover_level [CompactSpace Y] [μ.OuterRegular] {K : Set (Tape × Y)}
    (hk : IsClosed K) (n : ℕ) :
    ∃ U : Set (Tape × Y), IsOpen U ∧ (∀ x, μ {y | (x,y) ∈ U} ≤ cost n) ∧
      ∀ x, μ {y | (x,y) ∈ K} = 0 → ∀ y, (x,y) ∈ K → (x,y) ∈ U := by
  let I := {V : Set Y // IsOpen V ∧ μ V < cost n}
  let S := fun V : I => {x : Tape | ∀ y, (x,y) ∈ K → y ∈ V.val}
  have ho : ∀ V, IsOpen (S V) := by
    intro V
    have h := open_forall (hk.isOpen_compl.union (V.property.1.preimage continuous_snd))
    simpa only [S,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or] using h
  obtain ⟨D,hd,hsub,he,hh⟩ := disjoint_refine S ho
  let U := ⋃ V : I, D V ×ˢ V.val
  refine ⟨U,isOpen_iUnion fun V => (hd V).prod V.property.1,?_,?_⟩
  · intro x
    by_cases hx : ∃ V, x ∈ D V
    · obtain ⟨V,hv⟩ := hx
      apply le_trans _ V.property.2.le
      apply measure_mono
      intro y hy
      obtain ⟨W,hw,hy'⟩ := mem_iUnion.mp hy
      rwa [he hv hw]
    · rw [show {y | (x,y) ∈ U} = ∅ from eq_empty_of_forall_notMem fun y hy => by
        obtain ⟨V,hv,_⟩ := mem_iUnion.mp hy
        exact hx ⟨_,hv⟩,measure_empty]
      exact bot_le
  · intro x hx y hy
    obtain ⟨V,hv,hvo,hvm⟩ := ({y | (x,y) ∈ K}).exists_isOpen_lt_of_lt
      (μ := μ) (cost n) (by rw [hx]; exact cost_pos _)
    obtain ⟨W,hw⟩ := hh x ⟨⟨V,hvo,hvm⟩,fun _ h => hv h⟩
    exact mem_iUnion.mpr ⟨W,hw,hsub W hw y hy⟩

theorem positive [CompactSpace Y] [μ.OuterRegular] {K : Set (Tape × Y)} (hk : IsClosed K) :
    Cone fun v => ∀ x, degree x ≤ degree v → ∀ y, Good μ v y → (x,y) ∈ K →
      0 < μ {z | (x,z) ∈ K} := by
  choose U ho hb h using cover_level μ hk
  apply (test μ U ho hb).mono
  intro v hv x hx y hy hxy
  by_contra! hn
  exact hv x hx y hy fun n => h n x (nonpos_iff_eq_zero.mp hn) y hxy

/-- A nonempty compact choice can be made without destroying randomness
of a given point. -/
theorem basis {K : Set (Tape × Tape)} (hk : IsClosed K) :
    Cone fun x => ∀ y, Good μ x y → (∃ c, (x,c) ∈ K) →
      ∃ c, (x,c) ∈ K ∧ Good μ (weave x c) y := by
  let U := fun n => {p : Tape × Y | ∀ c, (p.1,c) ∈ K → (weave p.1 c,p.2) ∈ universal μ n}
  have ho : ∀ n, IsOpen (U n) := by
    intro n
    let f := fun q : (Tape × Y) × Tape => (q.1.1,q.2)
    let g := fun q : (Tape × Y) × Tape => (weave q.1.1 q.2,q.1.2)
    have h := open_forall ((hk.isOpen_compl.preimage (show Continuous f by unfold f; fun_prop)).union
      ((universal_open μ n).preimage (show Continuous g by
        exact (weave_ct (by fun_prop) continuous_snd).prodMk (by fun_prop))))
    simpa only [U,f,g,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or] using h
  apply (test μ (fun n => OpenCodes.clip μ (cost n) (U n))
    (fun n => OpenCodes.clip_open _ _ _ (ho n)) (fun _ => OpenCodes.clip_bound _ _ _)).mono
  rintro x hx y hy ⟨a,ha⟩
  by_contra! hn
  apply hx x le_rfl y hy
  intro n
  apply OpenCodes.clip_keep _ _ _ (ho n)
  · exact (measure_mono (show {z | (x,z) ∈ U n} ⊆
      {z | (weave x a,z) ∈ universal μ n} from fun z hz => hz a ha)).trans
      (universal_bound μ n _)
  · exact fun c hc => by_contra fun h => hn c hc (good_of_miss h)

#print axioms basis
end ML


namespace ML

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  [SecondCountableTopology Y] [SecondCountableTopology Z]
  [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure Y) (ν : Measure Z)

/-- Pulling back tests along a compact correspondence. The modulus can
be arbitrary and is absorbed by the cone base. At ambiguous inputs a
single random output suffices. -/
theorem good_relation [CompactSpace Z] {R : Set ((Tape × Y) × Z)}
    (hr : IsClosed R)
    (hb : ∀ n, ∃ k, ∀ r, ∀ U : Set Z, IsOpen U → ν U ≤ cost k →
      μ {y | ∀ z, ((r,y),z) ∈ R → z ∈ U} ≤ cost n) :
    Cone fun x => ∀ r, degree r ≤ degree x → ∀ y, Good μ x y →
      ∃ z, ((r,y),z) ∈ R ∧ Good ν x z := by
  choose k hk using hb
  let U := fun n => {p : Tape × Y | ∀ z, ((even p.1,p.2),z) ∈ R →
    (odd p.1,z) ∈ universal ν (k n)}
  have ho : ∀ n, IsOpen (U n) := by
    intro n
    let f := fun q : (Tape × Y) × Z => ((even q.1.1,q.1.2),q.2)
    let g := fun q : (Tape × Y) × Z => (odd q.1.1,q.2)
    have hf : Continuous f :=
      ((even_ct.comp (by fun_prop)).prodMk (by fun_prop)).prodMk continuous_snd
    have hg : Continuous g := (odd_ct.comp (by fun_prop)).prodMk continuous_snd
    have h := open_forall ((hr.isOpen_compl.preimage hf).union
      ((universal_open ν (k n)).preimage hg))
    simpa only [U,f,g,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or] using h
  have hu : ∀ n x, μ {y | (x,y) ∈ U n} ≤ cost n := by
    intro n x
    exact hk n (even x) _ ((universal_open ν (k n)).preimage
      (continuous_const.prodMk continuous_id)) (universal_bound ν (k n) (odd x))
  apply (test μ U ho hu).mono
  intro x hx r he y hy
  by_contra! hn
  apply hx (weave r x) (merge he le_rfl) y hy
  intro n
  simp only [U,mem_setOf_eq,even_weave,odd_weave]
  exact fun z hz => by_contra fun h => hn _ hz (good_of_miss h)

theorem good_map {f : Y → Z} [T2Space Z] [CompactSpace Z]
    (hf : Continuous f) (hp : MeasurePreserving f μ ν) [OpensMeasurableSpace Z] :
    Cone fun x => ∀ y, Good μ x y → Good ν x (f y) := by
  let R := {q : (Tape × Y) × Z | f q.1.2 = q.2}
  have h : IsClosed R := isClosed_eq (hf.comp (by fun_prop)) continuous_snd
  have hb : ∀ n, ∃ k, ∀ r, ∀ U : Set Z, IsOpen U → ν U ≤ cost k →
      μ {y | ∀ z, ((r,y),z) ∈ R → z ∈ U} ≤ cost n := by
    refine fun n => ⟨n,fun _ U hu h => ?_⟩
    rw [← hp.measure_preimage hu.measurableSet.nullMeasurableSet] at h
    exact le_trans (measure_mono fun y hy => hy _ rfl) h
  apply (good_relation μ ν h hb).mono
  intro x hx y hy
  obtain ⟨z,hz,hg⟩ := hx x le_rfl y hy
  exact (show f y = z from hz).symm ▸ hg

#print axioms good_relation
end ML


end Martin
end
