-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Bias

/-! # No persistent agreement

The losses at the first disagreeing trial are disjoint. A positive
probability of persistent balanced agreement would make the harmonic
sequence summable. The approximation errors are summable, so identical
outputs on two copies have probability zero.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Rows.Trials
open ML
variable {I : Type} [Countable I] [LinearOrder I] (A : Trials I)

def history (N k : ℕ) := {q | ∀ j < k, q ∈ A.agree (j+N)}

theorem history_step (N k) :
    A.history N (k+1) = A.history N k ∩ A.agree (k+N) := by
  ext q
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h k (by omega)⟩
  · rintro ⟨h,hk⟩ j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hh
    · exact hk
    · exact h j hh

theorem history_meas (N k) : MeasurableSet (A.history N k) := by
  induction k with
  | zero => simp [history]
  | succ k ih => rw [history_step]; exact ih.inter (A.agree_meas _)

theorem agree_prefix {j n : ℕ} {q t : Sample I} (hj : j < n)
    (h₁ : pre (A.c n) (A.L q) = pre (A.c n) (A.L t))
    (h₂ : pre (A.c n) (A.R q) = pre (A.c n) (A.R t)) :
    q ∈ A.agree j ↔ t ∈ A.agree j := by
  have hf := A.fits j
  have h := A.increasing.monotone (Nat.succ_le_of_lt hj)
  have hb := (A.P j).B_past hf (pre_sub h h₁)
  have he := (A.P j).past (pre_sub (A.increasing hj).le h₁)
  simp only [agree,mem_setOf_eq,obs,other,hb,he,hf.2 _ (pre_sub h h₂)]

theorem history_known (N k) : A.Known (k+N) (A.history N k) := by
  refine ⟨A.history_meas _ _,?_,?_⟩
  · intro q
    exact forall_congr' fun j => forall_congr' fun hj =>
      A.agree_prefix (Nat.add_lt_add_right hj N) (A.pre_F_turn q _) rfl
  · intro r z w
    exact forall_congr' fun j => forall_congr' fun hj =>
      A.agree_prefix (Nat.add_lt_add_right hj N)
        (A.pre_F_fresh r.1 _ z w) (A.pre_F_fresh r.2 _ z w)

def forever (N : ℕ) := {q | ∀ j : ℕ,
  q ∈ A.agree (j+N) ∧ A.prob (j+N) q ∈ Icc (1/4:ℝ) (3/4)}

theorem forever_meas (N) : MeasurableSet (A.forever N) := by
  rw [forever,setOf_forall]
  exact MeasurableSet.iInter fun j => (A.agree_meas _).inter
    (measurableSet_Icc.preimage (A.prob_test _).meas)

theorem forever_null (N) : joint I (A.forever N) = 0 := by
  let t := (3/16) * (joint I).real (A.forever N)
  let b := fun k => (joint I).real (A.history N k)
  have h : ∀ k, δ (k+N) * t ≤ b k - b (k+1) := by
    intro k
    have hh := A.lose_mass (A.history_known N k) (A.forever_meas N)
      (fun _ hx j _ => (hx j).1) (fun _ hx => (hx k).2)
    have he := measureReal_inter_add_diff (μ := joint I) (s := A.history N k)
      (A.agree_meas (k+N))
    rw [← A.history_step] at he
    exact hh.trans (le_of_eq (eq_sub_of_add_eq' he))
  by_contra hn
  have ht : 0 < t := mul_pos (by norm_num)
    (ENNReal.toReal_pos hn (measure_ne_top _ _))
  have hsum : Summable (fun k => δ (k+N) * t) := by
    apply summable_of_sum_range_le (c := b 0) (fun k => mul_nonneg (δ_pos _).le ht.le)
    intro n
    apply (Finset.sum_le_sum (s := Finset.range n) fun i _ => h i).trans
    rw [Finset.sum_range_sub']
    exact sub_le_self _ measureReal_nonneg
  apply δ_diverges
  apply (summable_nat_add_iff N).mp
  simpa only [mul_inv_cancel_right₀ ht.ne'] using hsum.mul_right t⁻¹

theorem no_collision {g : Mat I → Tape} (hg : A.Accurate g) :
    ∀ᵐ q ∂joint I, g (A.L q) ≠ g (A.R q) := by
  choose E _ he hb ht using hg
  have hs : ∑' n, law I (E n) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum he) ?_)
    simp only [cost,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two,inv_inv]
    norm_num
  have hx := ae_eventually_notMem hs
  have hy : ∀ᵐ q ∂joint I, ∀ N, q ∉ A.forever N :=
    ae_all_iff.mpr fun N => by simpa [ae_iff] using A.forever_null N
  filter_upwards [A.L_pmp.quasiMeasurePreserving.ae hx,
    A.R_pmp.quasiMeasurePreserving.ae hx,hy] with q hl hr hh
  intro heq
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.and hr)
  apply hh N
  intro j
  obtain ⟨hl',hr'⟩ := hN (j+N) (by omega)
  exact ⟨ht _ _ hl' _ hr' heq,hb _ _ hl'⟩

#print axioms no_collision
theorem conditional_diffuse {g : Mat I → Tape} (hg : A.Accurate g) :
    ∀ᵐ z ∂law I, ∀ y, ∀ᵐ r ∂coin, g (A.F r z) ≠ y := by
  have hh : ∀ᵐ q ∂(law I).prod twins,
      g (A.F q.2.1 q.1) ≠ g (A.F q.2.2 q.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (A.no_collision hg)
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with z hz
  intro y
  rw [ae_iff]
  by_contra hn
  let S := {r | ¬g (A.F r z) ≠ y}
  have hp : 0 < twins (S ×ˢ S) := by
    rw [twins,Measure.prod_prod]
    exact ENNReal.mul_pos hn hn
  apply hp.ne'
  apply measure_mono_null _ (ae_iff.mp hz)
  rintro ⟨r,s⟩ ⟨hr,hs⟩ hne
  exact hne ((not_not.mp hr).trans (not_not.mp hs).symm)

theorem diffuses {g f : Mat I → Tape} {B : Set (Mat I)}
    (hg : A.Accurate g) {e : Tape → Tape} (he : ∀ m ∈ B, g m = e (f m)) :
    A.change.Diffuses f B := by
  filter_upwards [A.conditional_diffuse hg,reg_ae] with z hz hz'
  intro y
  filter_upwards [hz (e y)] with r hr
  intro m hm h hb hf
  apply hr
  rw [A.graph_unique hm hz' h,he _ hb,hf]

#print axioms diffuses

end Rows.Trials

end Martin
end
