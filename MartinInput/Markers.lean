-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Accuracy

/-! # Delayed markers with simultaneous estimates

The first group is chosen before fixing a length that distinguishes
its rounded answers from the current answer. The second group controls
all bits through this longer length. The final length distinguishes
both groups and is inherited by every child.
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


def endpoint (s : Finset ℕ) : Tape := fun i => flag (i ∈ s)

structure Site where
  marks : Finset ℕ
  len : ℕ
  offset : ℕ
  deriving Inhabited

structure Key where
  n : ℕ
  site : Site
  b : Bool
  c : Bool
  deriving Inhabited

instance : Countable Key :=
  (show Function.Injective (fun a : Key =>
      (a.n,a.site.marks,a.site.len,a.site.offset,a.b,a.c)) from by
    rintro ⟨n,⟨s,k,l⟩,b,c⟩ ⟨n',⟨s',k',l'⟩,b',c'⟩
    simp; tauto).countable

def Key.here (a : Key) := endpoint a.site.marks

def Key.add (a : Key) (d : ℕ) :=
  insert (Nat.pair a.n (Sparse.col a.b a.c d)) a.site.marks

def Key.next (a : Key) (d : ℕ) := endpoint (a.add d)

theorem Key.next_eq (a : Key) (d) :
    a.next d = Sparse.put a.n a.here a.b a.c d := by
  ext i
  by_cases h : i = Nat.pair a.n (Sparse.col a.b a.c d) <;>
    simp [Key.next,Key.add,Key.here,Sparse.put,endpoint,h,flag]

theorem Key.limit (a : Key) : Tendsto a.next atTop (𝓝 a.here) := by
  rw [show a.next = Sparse.put a.n a.here a.b a.c from funext a.next_eq]
  exact Sparse.put_lim _ _ _ _

def budget (n : ℕ) := (1/8:ℝ) * (1/2:ℝ)^n

theorem budget_pos (n) : 0 < budget n := by unfold budget; positivity

theorem budget_bound (n) : budget n ≤ 1/8 :=
  mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem budget_step (n) : budget (n+1) + budget (n+1) = budget n := by
  unfold budget
  rw [pow_succ]
  ring

structure Plan where
  L : Lot
  R : Lot
  mid : ℕ
  len : ℕ

def Plan.all (P : Plan) := P.L.fork P.R

def Plan.grows (P : Plan) (a : Key) :=
  a.site.len ≤ P.mid ∧ P.mid ≤ P.len ∧ a.n+1 ≤ P.len

def First (a : Key) (L : Lot) : Finset Tape :=
  insert a.here (L.options.image a.next)

def Accurate (F : Forecast μ) (a : Key) (P : Plan) (m : X) :=
  Close F a.next a.here P.L a.site.len (budget (a.n+1)) m ∧
  Separate F (First a P.L) P.mid m ∧
  Close F a.next a.here P.R P.mid (budget (a.n+1)) m ∧
  Separate F (P.all.options.image a.next) P.len m

theorem plan_exists (F : Forecast μ) (a : Key) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Plan, P.grows a ∧ μ.real {m | ¬ Accurate F a P m} ≤ ε := by
  have he : 0 < ε/4 := by linarith
  obtain ⟨L,hL⟩ := close_choice F a.limit a.site.len (budget_pos (a.n+1)) he
  obtain ⟨k,hk,hk'⟩ := separate_choice F (First a L) a.site.len he
  obtain ⟨R,hR⟩ := close_choice F a.limit k (budget_pos (a.n+1)) he
  obtain ⟨l,hl,hl'⟩ := separate_choice F ((L.fork R).options.image a.next) (max k (a.n+1)) he
  let P : Plan := ⟨L,R,k,l⟩
  refine ⟨P,⟨hk,(le_max_left _ _).trans hl,(le_max_right _ _).trans hl⟩,?_⟩
  have add : ∀ {A B : X → Prop}, μ.real {m | ¬(A m ∧ B m)} ≤
      μ.real {m | ¬A m} + μ.real {m | ¬B m} := by
    intro A B
    apply le_trans _ (measureReal_union_le _ _)
    refine measureReal_mono ?_
    exact fun m h => or_iff_not_imp_left.mpr fun hn hb => h ⟨not_not.mp hn,hb⟩
  unfold Accurate
  refine add.trans ?_
  exact (add_le_add hL (add.trans (add_le_add hk'
    (add.trans (add_le_add hR hl'))))).trans (by linarith)

#print axioms plan_exists
structure Rules where
  plan : Key → Plan
  grows : ∀ a, (plan a).grows a

def Sound (F : Forecast μ) (m : X) :=
  ∀ s n b, (endpoint s,m) ∈ F.U n b → 7/8 < agree b (F.e (endpoint s) n m)

def Ready (F : Forecast μ) (R : Rules) (m : X) :=
  Sound F m ∧ ∃ N, ∀ a : Key, N ≤ a.n → Accurate F a (R.plan a) m

open ML in
theorem rules_exist (F : Forecast μ) : ∃ R : Rules, ∀ᵐ m ∂μ, Ready F R m := by
  obtain ⟨f,hf⟩ := exists_surjective_nat Key
  let e := Function.surjInv hf
  have he : ∀ a, f (e a) = a := Function.rightInverse_surjInv hf
  choose P hg hP using fun n => plan_exists F (f n)
    (ENNReal.toReal_pos (cost_pos n).ne' (cost_ne_top n))
  let D := fun n => {m | ¬Accurate F (f n) (P n) m}
  have hb : ∀ n, μ (D n) ≤ cost n := by
    intro n
    have h := ENNReal.ofReal_le_ofReal (hP n)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _),
        ENNReal.ofReal_toReal (cost_ne_top _)] at h
    exact h
  have hs : ∑' n, μ (D n) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_)
    rw [show cost = fun n => (2⁻¹ : ℝ≥0∞)^n from rfl,ENNReal.tsum_geometric,
       ENNReal.one_sub_inv_two,inv_inv]
    norm_num
  have ha : ∀ᵐ m ∂μ, Sound F m :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun n => F.sound (endpoint s) n
  let R : Rules := ⟨fun a => P (e a),fun a => by simpa only [he] using hg (e a)⟩
  refine ⟨R,?_⟩
  filter_upwards [ha,ae_eventually_notMem hs] with m hm ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  let M := (Finset.range N).sup (fun i => (f i).n)
  refine ⟨hm,M+1,fun a h => ?_⟩
  have hl : N ≤ e a := by
    by_contra! h'
    have hh : (f (e a)).n ≤ M := Finset.le_sup (f := fun i => (f i).n)
      (Finset.mem_range.mpr h')
    rw [he] at hh
    omega
  have hk : Accurate F (f (e a)) (P (e a)) m := not_not.mp (hN _ hl)
  rw [he] at hk
  exact hk

#print axioms rules_exist

end Mixture

end Martin
end
