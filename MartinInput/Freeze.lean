-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Marks

/-! # Minimizing while retaining positive measure

Minimize over all parameters in a compact set of random tapes at once.
A parameter witnessing the minimum is random over the minimum together
with the base. Its compact fiber therefore has positive measure. In
particular this proof never takes the intersection of a long family of
positive-measure sets on the grounds of positivity alone.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace Mark
open Least OpenCodes ML
variable {I : Type} [Countable I]

/-- A name with a continuous retraction, also when I is empty. -/
theorem names (I : Type) [Countable I] :
    ∃ (d : Cube I → Tape) (read : Tape → Cube I), Continuous d ∧ Continuous read ∧
      ∀ m, read (d m) = m := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  let d := fun m : Cube I => Function.extend e m (fun _ => false)
  refine ⟨d,fun x i => x (e i),?_,continuous_pi fun i => continuous_apply _,?_⟩
  · apply continuous_pi
    intro n
    by_cases h : ∃ i, e i = n
    · obtain ⟨i,rfl⟩ := h
      simp only [d,he.extend_apply]
      exact continuous_apply _
    · simp only [d,Function.extend_apply' _ _ n h]
      exact continuous_const
  · exact fun m => funext fun i => he.extend_apply _ _ _

theorem protect {D : Set Tape} (hc : IsClosed D) (hp : 0 < coin D) :
    ∃ H : Set (Tape × Tape), IsClosed H ∧ (∀ x, ∃ r, (x,r) ∈ H) ∧
      ∀ ⦃x r⦄, (x,r) ∈ H → r ∈ D ∧ Good coin x r := by
  obtain ⟨n,hn⟩ := (cost_lim.eventually (gt_mem_nhds hp)).exists
  refine ⟨Prod.snd ⁻¹' D ∩ (universal coin n)ᶜ,(hc.preimage continuous_snd).inter
    (universal_open _ _).isClosed_compl,?_,fun _ _ h => ⟨h.1,good_of_miss h.2⟩⟩
  intro x
  by_contra! h
  have hs : D ⊆ {r | (x,r) ∈ universal coin n} :=
    fun r hr => by_contra fun hn => h r ⟨hr,hn⟩
  exact not_lt.mpr ((measure_mono hs).trans (universal_bound coin n x)) hn

theorem positive_fibers {K : Set ((Tape × Tape) × Cube I)} (hk : IsClosed K) :
    Cone fun x => ∀ r m, Good coin x r → Good (fair I) (weave x r) m → ((x,r),m) ∈ K →
      0 < coin {s | ((x,s),m) ∈ K} := by
  obtain ⟨d,g,hd,hg,he⟩ := names I
  let f := fun p : Tape × Tape => ((even p.1,p.2),g (odd p.1))
  have hf : Continuous f := ((even_ct.comp continuous_fst).prodMk continuous_snd).prodMk
    (hg.comp (odd_ct.comp continuous_fst))
  obtain ⟨a,ha⟩ := reverse_join (fair I) hd
  obtain ⟨b,hb⟩ := ML.positive coin (hk.preimage hf)
  refine ⟨weave a b,?_⟩
  intro x hx r m hr hm h
  have hg' := ha x ((left _ _).trans hx) r hr m hm
  have hkey : (weave x (d m),r) ∈ f ⁻¹' K := by simpa [f,he] using h
  have hpos := hb _ (((right a b).trans hx).trans (left _ _)) _ le_rfl r hg' hkey
  simpa [f,he] using hpos

variable [LinearOrder I] [WellFoundedLT I]

/-- K may vary jointly with the base and the random parameter. -/
theorem freeze {K : Set ((Tape × Tape) × Cube I)} (hk : IsClosed K)
    {D : Set Tape} (hc : IsClosed D) (hp : 0 < coin D) :
    Cone fun x =>
      (∀ r ∈ D, Good coin x r → ∃ m, Minimum {y | ((x,r),y) ∈ K} m ∧
        Good (fair I) (weave x r) m) →
      ∃ m, Mark x m ∧ 0 < coin {r | r ∈ D ∧ Good coin x r ∧
        Minimum {y | ((x,r),y) ∈ K} m} := by
  obtain ⟨H,hH,hn,hr⟩ := protect hc hp
  let C := K ∩ Prod.fst ⁻¹' H
  have hc' : IsClosed C := hk.inter (hH.preimage continuous_fst)
  let B := {p : Tape × Cube I | ∃ r, ((p.1,r),p.2) ∈ C}
  have hb : IsClosed B := closed_exists (S := {q : (Tape × Cube I) × Tape |
      ((q.1.1,q.2),q.1.2) ∈ C}) (hc'.preimage (by fun_prop))
  apply ((of_family hb).and (positive_fibers hc')).mono
  rintro x ⟨hx,hpos⟩ h
  let A := {y | (x,y) ∈ B}
  have ha : IsCompact A :=
    (hb.preimage (show Continuous (fun y => (x,y)) from continuous_const.prodMk
      continuous_id)).isCompact
  have hne : A.Nonempty := by
    obtain ⟨r,hr'⟩ := hn x
    obtain ⟨m,hm,_⟩ := h r (hr hr').1 (hr hr').2
    exact ⟨m,r,hm.1,hr'⟩
  let m := pick A
  have hm : Minimum A m := minimum ha hne
  have hmin : ∀ r, ((x,r),m) ∈ C → Minimum {y | ((x,r),y) ∈ K} m := by
    intro r hs
    exact hm.restrict (fun y hy => ⟨r,hy,hs.2⟩) hs.1
  obtain ⟨r,hs⟩ := hm.1
  obtain ⟨hd,hg⟩ := hr hs.2
  obtain ⟨z,hz,hz'⟩ := h r hd hg
  have hgood : Good (fair I) (weave x r) m := (unique hz (hmin r hs)) ▸ hz'
  refine ⟨m,hx x le_rfl m (ML.mono hgood (left _ _)) hm,
    (hpos r m hg hgood hs).trans_le (measure_mono ?_)⟩
  exact fun s hs => ⟨(hr hs.2).1,(hr hs.2).2,hmin s hs⟩

#print axioms freeze
end Mark

end Martin
end
