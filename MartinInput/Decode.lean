-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import View

/-! # Open bit reports for an arbitrary Borel map

One integer of advice selects a partial decoder. For all sufficiently
high oracles, every random minimum over an input computable by that
oracle admits such a decoder. The decoders are fixed before the oracle
is chosen.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

open Least ML Rows

structure Report (X : Type) [TopologicalSpace X] where
  U : ℕ → Bool → Set X
  opens : ∀ n b, IsOpen (U n b)
  unique : ∀ ⦃n b b' x⦄, x ∈ U n b → x ∈ U n b' → b = b'

def Report.Reads {X : Type} [TopologicalSpace X] (R : Report X) (x : X) (y : Tape) :=
  ∀ n, x ∈ R.U n (y n)

namespace Gates
variable {I : Type} [LinearOrder I] [Countable I] {K : Set (Tape × Mat I)}
    {v : Tape → Cube I}

theorem local_size {i : I} {s : View i} {d}
    (h : ∀ a, coin {w | (a,w) ∈ s.err} ≤ cost d) (t) :
    law I {m | atRow i (t,m) ∈ s.err} ≤ cost d := by
  have ho : IsOpen {m | atRow i (t,m) ∈ s.err} :=
    s.open_err.preimage ((atRow_ct i).comp (continuous_const.prodMk continuous_id))
  rw [put_prob i ho.measurableSet]
  apply le_trans _ (show (∫⁻ _ : Mat I, cost d ∂law I) = cost d by simp).le
  apply lintegral_mono
  intro m
  simp only [mem_setOf_eq,atRow,pre_put,row_put,if_true]
  exact h (t,pre i m)

variable [WellFoundedLT I]

theorem build_views (hv : ∀ i, OpenAt v i) (hk : IsClosed K) (d : I → ℕ) :
    ∃ s : ∀ i, View i, ∀ i, Step v K i (d i) (fun j => s j.val) (s i) := by
  let F := fun i (rec : ∀ j, j < i → View j) =>
    (step_exists (hv i) hk (d i) (fun j => rec j.val j.property)).choose
  let s := wellFounded_lt.fix (C := View) F
  refine ⟨s,fun i => ?_⟩
  have he : s i = F i (fun j _ => s j) := WellFounded.fix_eq _ _ _
  rw [he]
  exact (step_exists (hv i) hk (d i) _).choose_spec

theorem at_level (hv : ∀ i, OpenAt v i) (hk : IsClosed K) (out : ℕ → I) (k : ℕ) :
    ∃ (R : Report (Tape × Mat I)) (E : Set (Tape × Mat I)), IsOpen E ∧
      (∀ t, law I {m | (t,m) ∈ E} ≤ cost k) ∧
      ∀ t m, Minimum {z | (t,z) ∈ K} m → (t,m) ∉ E →
      R.Reads (t,m) (fun n => v t (out n)) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  obtain ⟨s,hs⟩ := build_views hv hk (fun i => k+1+e i)
  let E := ⋃ i, atRow i ⁻¹' (s i).err
  have ho : IsOpen E := isOpen_iUnion fun _ => (s _).open_err.preimage (atRow_ct _)
  have hb : ∀ t, law I {m | (t,m) ∈ E} ≤ cost k := by
    intro t
    change law I (Prod.mk t ⁻¹' E) ≤ _
    unfold E
    rw [preimage_iUnion,← cost_sum k]
    apply le_trans (measure_iUnion_le _)
    exact (ENNReal.tsum_le_tsum fun i => local_size (hs i).1 t).trans
      (ENNReal.tsum_comp_le_tsum_of_injective he fun i => cost (k+1+i))
  let V := fun n b => atRow (out n) ⁻¹' (s (out n)).say b
  have hV : ∀ n b, IsOpen (V n b) := fun n b => ((s _).open_say b).preimage (atRow_ct _)
  choose D hD hd hdis hall using fun n => disjoint_refine (V n) (hV n)
  let R : Report (Tape × Mat I) := ⟨D,hD,fun {n _ _ _} h h' => hdis n h h'⟩
  refine ⟨R,E,ho,hb,fun t m hm herr n => ?_⟩
  have h : ∀ i, Says (s i) (atRow i (t,m)) (v t i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      exact (hs i).2 _ _ hm (fun j => ih j j.property)
        (fun he => herr (mem_iUnion.mpr ⟨i,he⟩))
  obtain ⟨b,hb⟩ := hall n (t,m) ⟨v t (out n),(h (out n) _).mpr rfl⟩
  have heq : v t (out n) = b := (h (out n) b).mp (hd n b hb)
  change (t,m) ∈ D n (v t (out n))
  rwa [heq]

theorem decode (hv : ∀ i, OpenAt v i) (hk : IsClosed K) (out : ℕ → I) :
    ∃ R : ℕ → Report (Tape × Mat I), Cone fun x => ∀ t, degree t ≤ degree x →
      ∀ m, Minimum {z | (t,z) ∈ K} m → Good (law I) x m →
      ∃ k, (R k).Reads (t,m) (fun n => v t (out n)) := by
  choose R E ho hb hs using at_level hv hk out
  refine ⟨R,(ML.test _ E ho hb).mono fun x hx t ht m hm hg => ?_⟩
  obtain ⟨k,hk⟩ := not_forall.mp (hx t ht m hg)
  exact ⟨k,hs k t m hm hk⟩

theorem seed_reports {f q : Tape → Tape} (hf : Measurable f) (hq : Continuous q) :
    ∃ (B : Board) (R : ℕ → Report (Tape × Mat B.ι)), Cone fun x => ∀ t, degree t ≤ degree x →
      ∀ m, Minimum (Mark.core (Pos B.ι) (q t)) m → Good (law B.ι) x m →
        ∃ k, (R k).Reads (t,m) (f t) := by
  obtain ⟨B,out,he⟩ := represent hf
  let K := {p : Tape × Mat B.ι | p.2 ∈ Mark.core (Pos B.ι) (q p.1)}
  have hk : IsClosed K := Mark.core_closed.preimage ((hq.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R,hr⟩ := decode B.gate hk out
  refine ⟨B,R,hr.mono fun x hx t ht m hm hg => ?_⟩
  simpa only [he] using hx t ht m hm hg

#print axioms seed_reports
end Gates

end Martin
end
