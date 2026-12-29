-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Runs

/-! # The infinite closed relation

The selected output stabilizes row by row. To define the graph relation,
splice the output up to each cut to the unchanged raw tail and check
one block at a time. This definition also describes the admissible
boundary values at nonunique binary names.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

theorem closed_cases {X Y : Type} [TopologicalSpace X] {a : X → Y}
    (ha : IsLocallyConstant a) {S : Y → Set X} (hs : ∀ y, IsClosed (S y)) :
    IsClosed {x | x ∈ S (a x)} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ha x,
    (hs (a x)).isOpen_compl.mem_nhds hx] with z hz hz'
  change z ∉ S (a z)
  rw [hz]
  exact hz'

namespace Rows.Trials
open Least

variable {I : Type} [LinearOrder I] [Countable I] (A : Trials I)

def F (r : Tape) (z : Mat I) : Mat I :=
  fun p => A.run r (A.covers (ofLex p).1).choose z p

theorem F_meas : Measurable (fun q : Tape × Mat I => A.F q.1 q.2) :=
  measurable_pi_lambda _ (fun p => (measurable_pi_apply p).comp
    (A.run_meas (A.covers (ofLex p).1).choose))

theorem F_row (r z) {i n} (hi : i < A.c n) :
    row i (A.F r z) = row i (A.run r n z) := by
  let k := (A.covers i).choose
  have hk : i < A.c k := (A.covers i).choose_spec
  change row i (A.run r k z) = _
  rcases le_total k n with h|h
  · exact (pre_eq.mp (A.run_pre h r z) i hk).symm
  · exact pre_eq.mp (A.run_pre h r z) i hi

theorem F_pre (n r z) : pre (A.c n) (A.F r z) = pre (A.c n) (A.run r n z) :=
  pre_eq.mpr fun _ h => A.F_row r z h

theorem F_splice (n r z) : splice (A.c n) (A.F r z) z = A.run r n z :=
  (splice_congr (A.F_pre n r z) z).trans (A.run_fix r n z)

def graph : Set ((Tape × Mat I) × Mat I) :=
  {q | pre (A.c 0) q.1.2 = pre (A.c 0) q.2 ∧
    ∀ n, (splice (A.c (n+1)) q.1.2 q.2, splice (A.c n) q.1.2 q.2) ∈ (A.step n (q.1.1 n)).R}

theorem graph_closed : IsClosed A.graph := by
  unfold graph
  rw [setOf_and,setOf_forall]
  refine (isClosed_eq ((pre_ct _).comp continuous_fst.snd)
    ((pre_ct _).comp continuous_snd)).inter (isClosed_iInter fun n => ?_)
  have hc : ∀ k, Continuous (fun q : (Tape × Mat I) × Mat I => splice (A.c k) q.1.2 q.2) :=
    fun k => (splice_ct _).comp (continuous_fst.snd.prodMk continuous_snd)
  apply closed_cases (a := fun q : (Tape × Mat I) × Mat I => q.1.1 n)
    (S := fun b => {q | (splice (A.c (n+1)) q.1.2 q.2,splice (A.c n) q.1.2 q.2) ∈
      (A.step n b).R})
  · exact fun _ => (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_fst.fst)
  · exact fun b => (A.step n b).closed.preimage ((hc (n+1)).prodMk (hc n))

theorem F_hit (r z) : ((r,A.F r z),z) ∈ A.graph := by
  refine ⟨A.F_pre 0 r z,fun n => ?_⟩
  change (splice (A.c (n+1)) (A.F r z) z, splice (A.c n) (A.F r z) z) ∈ (A.step n (r n)).R
  rw [F_splice,F_splice,run_succ]
  exact (A.step n (r n)).hit _

variable {m z m' z' : Mat I} {r : Tape}

theorem cut_hit (h : ((r,m),z) ∈ A.graph) (n) :
    (splice (A.c n) m z,z) ∈ (A.stages r n).R := by
  induction n with
  | zero =>
    change splice (A.c 0) m z = z
    exact (splice_congr (show pre (A.c 0) m = pre (A.c 0) z from h.1) z).trans (splice_self _ _)
  | succ n ih => exact ⟨_,ih,h.2 n⟩

theorem graph_unique (hm : Reg m) (hz : Reg z) (h : ((r,m),z) ∈ A.graph) : A.F r z = m := by
  apply ext
  intro i
  obtain ⟨n,hn⟩ := A.covers i
  have he : A.run r n z = splice (A.c n) m z :=
    (A.stages r n).unique (hm.splice hz _) hz (A.cut_hit h n) ((A.stages r n).hit z)
  rw [A.F_row r z hn,he,row_splice,if_pos hn]

theorem graph_order (hm : Reg m) (hz : Reg z) (h : ((r,m),z) ∈ A.graph)
    (h' : ((r,m'),z') ∈ A.graph) (hl : Before z' z) : Before m' m := by
  obtain ⟨i,hi,hb⟩ := before_iff.mp hl
  obtain ⟨n,hn⟩ := A.covers i
  obtain ⟨he,he'⟩ := (A.stages r n).strict (hm.splice hz _) hz
    (A.cut_hit h n) (A.cut_hit h' n) (pre_eq.mpr hi) hb
  rw [pre_splice_le hn.le,pre_splice_le hn.le] at he
  rw [row_splice,row_splice,if_pos hn,if_pos hn] at he'
  exact before_iff.mpr ⟨i,pre_eq.mp he,he'⟩

#print axioms graph_order
#print axioms graph_unique
end Rows.Trials

end Martin
end
