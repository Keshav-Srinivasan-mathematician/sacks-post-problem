-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Capture
import Readings

/-! # Part I of Martin's conjecture for Borel maps

After sparse coding, a random minimum is held fixed on a positive
set of parameters. Almost surely the output degree is the degree
at the base. One of its countably many representatives is therefore
reported with positive probability. The sparse prediction theorem
puts it in the fixed Borel list furnished by the coding tree.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200


open Rows Least Estimates ML

theorem positive_label {D : Set Tape} (hd : D.Countable) {U : Set Tape} (hu : 0 < coin U)
    {P : Tape → Tape → Prop} (h : ∀ᵐ r ∂coin, r ∈ U → ∃ y ∈ D, P r y) :
    ∃ y ∈ D, coin {r | P r y} ≠ 0 := by
  by_contra! hn
  have ht : ∀ᵐ r ∂coin, ∀ y ∈ D, ¬P r y := by
    apply (ae_ball_iff hd).mpr
    intro y hy
    simpa only [ae_iff,not_not] using hn y hy
  apply hu.ne'
  apply measure_mono_null _ (ae_iff.mp (h.and ht))
  intro r hr hp
  obtain ⟨y,hy,he⟩ := hp.1 hr
  exact hp.2 y hy he

section
variable {I : Type} [LinearOrder I] [Countable I] [WellFoundedLT I]
    {A : Tape → TuringDegree} {F : Forecast (law I)} {K : Set (Tape × Mat I)}

theorem presented_list (hi : Invariant A) (hs : Stable A) (hc : Realized A)
    (hp : Presentation A F K) :
    ∃ L : ℕ → Mat I → Tape, (∀ i, Measurable (L i)) ∧
      Cone fun x => ∃ m, Mark x m ∧ ∃ n, A x = degree (L n m) := by
  obtain ⟨R,L,hl,hr⟩ := Mixture.sparse_predictions F
  obtain ⟨hk,a,ha⟩ := hp
  let V := {q : (Tape × Tape) × Mat I | (R.encode q.1.1 q.1.2,q.2) ∈ K}
  have hv : IsClosed V := hk.preimage ((R.encode_ct.comp continuous_fst).prodMk continuous_snd)
  have hf := Mark.freeze hv isClosed_univ (show 0 < coin univ by simp)
  have he := avoids_null (law I) (ae_iff.mp hr)
  refine ⟨L,hl,((hf.and he).and (hs.and ((Cone.up a).and R.encode_degree))).mono ?_⟩
  rintro x ⟨⟨hx,hx'⟩,hst,hbase,hdeg⟩
  have htop : ∀ r, degree a ≤ degree (R.encode x r) :=
    fun r => (hbase.trans (left x r)).trans_eq (hdeg r).symm
  have hall : ∀ r, ∃ m, Minimum {z | ((x,r),z) ∈ V} m ∧ Good (law I) (weave x r) m := by
    intro r
    obtain ⟨m,hm,hg,_⟩ := ha _ (htop r)
    exact ⟨m,hm,ML.mono hg (hdeg r).ge⟩
  obtain ⟨m,hm,hpos⟩ := hx (fun r _ _ => hall r)
  have hcap := not_not.mp (hx' m hm.1)
  have hex : ∃ y ∈ Reps A x, coin {r | F.Reports (R.encode x r) m y} ≠ 0 := by
    apply positive_label (reps_small hc x) hpos
    filter_upwards [hst] with r hr
    rintro ⟨_,_,hmin⟩
    obtain ⟨z,hz,_,y,hy,hy'⟩ := ha _ (htop r)
    have heq : z = m := Least.unique hz hmin
    exact ⟨y,hy.trans ((hi (hdeg r)).trans hr),heq ▸ hy'⟩
  obtain ⟨y,hy,hy'⟩ := hex
  obtain ⟨i,hi'⟩ := hcap x y hy'
  exact ⟨m,hm,i,Eq.trans (Eq.symm hy) (congrArg degree hi'.symm)⟩

end

/-- A Borel Turing-invariant map is either constant in degree on a cone
or above the identity on a cone. -/
theorem borel_partI {f : Tape → Tape} (hf : Measurable f) (hi : Invariant (Output f)) :
    PartI (Output f) := by
  by_cases hd : Dominates (Output f)
  · exact Or.inr hd
  have hs := (borel_stable_iff hf hi).mpr hd
  obtain ⟨B,F,K,hp⟩ := Estimates.present hf hi hs
  obtain ⟨L,hl,hc⟩ := presented_list hi hs (output_realized f) hp
  exact Rows.borel_list hf hi hl hc.cofinal

#print axioms presented_list
#print axioms borel_partI

end Martin
end
