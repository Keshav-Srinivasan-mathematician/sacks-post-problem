-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Coding

/-! # Passing an estimate up the coding tree

A bound at every child passes to the parent for each inherited bit.
For the second group alone the same proof passes a bound for every
bit in the longer, intermediate display.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

set_option linter.unusedSectionVars false
namespace Mixture
open Estimates Estimates.Survey Cyl
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]


def value (F : Forecast μ) (m : X) (j : ℕ) (b : Bool) (n : ℕ) (u : Tape) :=
  agree b (F.e u j m) + budget n

variable {F : Forecast μ} {m : X} {R : Rules} {x r : Tape} {s : Set Tape}
  {j n : ℕ} {b : Bool}

theorem value_nonneg (F : Forecast μ) (m : X) (j b n u) : 0 ≤ value F m j b n u := by
  refine add_nonneg ?_ (budget_pos _).le
  cases b
  · exact sub_nonneg.mpr ((F.score u j).bound m)
  · exact (F.score u j).pos m

theorem Cover.round {k u} (h : Cover s k r (value F m j b n u))
    (hb : Big s (7/8) k r) : rounded F u m j = b := by
  apply rounded_eq
  have ht := h.high hb
  unfold value at ht
  linarith [budget_bound n]

theorem value_bound {a : Key} {T : Lot} {k} (hc : Close F a.next a.here T k
    (budget (a.n+1)) m) (hj : j < k) (b) :
    T.mean (fun d => value F m j b (a.n+1) (a.next d)) ≤ value F m j b a.n a.here := by
  have hh := abs_le.mp (hc j hj)
  let f := fun d => F.e (a.next d) j m
  change -budget (a.n+1) ≤ T.mean f - F.e a.here j m ∧
    T.mean f - F.e a.here j m ≤ budget (a.n+1) at hh
  cases b
  · simp only [value,agree,Bool.false_eq_true,if_false,Lot.mean_add,Lot.mean_sub,Lot.mean_const]
    change 1 - T.mean f + budget (a.n+1) ≤ _
    linarith [budget_step a.n]
  · simp only [value,agree,if_true,Lot.mean_add,Lot.mean_const]
    change T.mean f + budget (a.n+1) ≤ _
    linarith [budget_step a.n]

def Bound (F : Forecast μ) (m : X) (R : Rules) (x : Tape) (s : Set Tape)
    (j : ℕ) (b : Bool) (n : ℕ) :=
  ∀ r, j < (R.stage x r n).len → Cover s (R.stage x r n).offset r
    (value F m j b n (endpoint (R.stage x r n).marks))

theorem next_bound (hb : Bound F m R x s j b (n+1))
    (hj : j < (R.plan (R.key x r n)).len) :
    let a := R.key x r n
    let T := (R.plan a).all
    ∀ t ∈ cell a.site.offset r, Cover s (T.draw a.site.offset t).2 t
      (value F m j b (n+1) (a.next (T.draw a.site.offset t).1)) := by
  intro a T t ht
  have he := R.child_eq (x := x) (n := n) ht
  have hh := hb t
  rw [he] at hh
  exact hh hj

theorem pass (hs : MeasurableSet s)
    (ha : ∀ r, Accurate F (R.key x r n) (R.plan (R.key x r n)) m)
    (hb : Bound F m R x s j b (n+1)) : Bound F m R x s j b n := by
  intro r hj
  let a := R.key x r n
  let P := R.plan a
  have hl : j < P.mid := lt_of_lt_of_le hj (R.grows a).1
  have ht : j < P.len := hl.trans_le (R.grows a).2.1
  let f := fun d => value F m j b (n+1) (a.next d)
  have hcov : Cover s a.site.offset r (P.all.mean f) :=
    P.all.cover hs _ (next_bound hb ht)
  apply hcov.mono
  have hL : P.L.mean f ≤ value F m j b n a.here := value_bound (ha r).1 hj _
  have hR : P.R.mean f ≤ value F m j b n a.here := value_bound (ha r).2.2.1 hl _
  change (P.L.mean f + P.R.mean f)/2 ≤ value F m j b n a.here
  linarith

theorem pass_second (hs : MeasurableSet s)
    (ha : Accurate F (R.key x r n) (R.plan (R.key x r n)) m)
    (hb : Bound F m R x s j b (n+1)) (hj : j < (R.plan (R.key x r n)).mid)
    {z} (hz : z ∈ cell (R.stage x r n).offset r) (hz' : z (R.stage x r n).offset = true) :
    Cover s ((R.stage x r n).offset+1) z
      (value F m j b n (endpoint (R.stage x r n).marks)) := by
  let a := R.key x r n
  let P := R.plan a
  have ht : j < P.len := hj.trans_le (R.grows a).2.1
  let f := fun d => value F m j b (n+1) (a.next d)
  have hcov : Cover s (a.site.offset+1) z (P.R.mean f) := by
    apply P.R.cover hs
    intro t h
    have hn := next_bound hb ht t (sub (Nat.le_succ _) hz h)
    have he : t a.site.offset = true := (h _ (Nat.lt_succ_self _)).trans hz'
    change Cover s (P.all.draw a.site.offset t).2 t (f (P.all.draw a.site.offset t).1) at hn
    simpa only [Plan.all,Lot.draw,he,if_true] using hn
  exact hcov.mono (value_bound ha.2.2.1 hj _)

#print axioms pass
#print axioms pass_second
theorem terminal (hs : IsCompact s) (hm : Sound F m)
    (hr : ∀ t ∈ s, (R.encode x t,m) ∈ F.U j b) (n : ℕ) :
    ∃ q ≥ n, Bound F m R x s j b q := by
  have hc : IsCompact (R.encode x '' s) :=
    hs.image (R.encode_ct.comp (Continuous.prodMk_right x))
  have ho : IsOpen {w | (w,m) ∈ F.U j b} := (F.opens _ _).preimage (Continuous.prodMk_left m)
  obtain ⟨V,hV,hM,he⟩ := clopen_approx ho
  have hsub : R.encode x '' s ⊆ ⋃ i, V i := by
    rw [he]
    rintro _ ⟨t,ht,rfl⟩
    exact hr t ht
  obtain ⟨l,hl⟩ := hc.elim_directed_cover V (fun i => (hV i).isOpen) hsub hM.directed_le
  obtain ⟨a,ha⟩ := Bits.finite_bits (hV l)
  let q := max n (a.sup (fun i => i.unpair.1)+1)
  have hq : ∀ t ∈ s, (endpoint (R.stage x t q).marks,m) ∈ F.U j b := by
    intro t ht
    have h : endpoint (R.stage x t q).marks ∈ V l := by
      apply ha _ _ _ (hl (mem_image_of_mem _ ht))
      intro i hi
      have hh := Finset.le_sup (f := fun i => i.unpair.1) hi
      exact (R.bit_eq x t q i (lt_of_lt_of_le (Nat.lt_succ_of_le hh) (le_max_right _ _))).symm
    exact (show endpoint (R.stage x t q).marks ∈ {w | (w,m) ∈ F.U j b} by
      rw [← he]; exact mem_iUnion.mpr ⟨l,h⟩)
  refine ⟨q,le_max_left _ _,fun r _ => ?_⟩
  by_cases h : (s ∩ cell (R.stage x r q).offset r).Nonempty
  · obtain ⟨t,ht,ht'⟩ := h
    have ht'' := hq t ht
    rw [R.stage_agree (mem _ _) ht'] at ht''
    apply Cover.mono (a := 7/8)
    · exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by norm_num)
    · exact (hm _ _ _ ht'').le.trans (le_add_of_nonneg_right (budget_pos _).le)
  · rw [Cover,not_nonempty_iff_eq_empty.mp h,measureReal_empty,mul_zero]
    exact mul_nonneg (value_nonneg _ _ _ _ _ _) measureReal_nonneg

def Late (F : Forecast μ) (m : X) (R : Rules) (n : ℕ) :=
  ∀ a : Key, n ≤ a.n → Accurate F a (R.plan a) m

theorem propagate (hs : IsCompact s) (hm : Sound F m) (hn : Late F m R n)
    (hr : ∀ t ∈ s, (R.encode x t,m) ∈ F.U j b) :
    Bound F m R x s j b n := by
  obtain ⟨q,hq,h⟩ := terminal hs hm hr n
  exact Nat.decreasingInduction' (P := Bound F m R x s j b)
    (fun k _ hk => pass hs.isClosed.measurableSet (fun r => hn _ hk)) hq h

#print axioms propagate

end Mixture

end Martin
end
