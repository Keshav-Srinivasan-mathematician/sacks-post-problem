import DncFixed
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

open Effective.Coordinates (address)

/-! Arbitrary precision by sampling. A single natural number L increases
all sample sizes at once. Almost every tape works for some L. -/

def rad (n : ℕ) : ℝ := (1/2)^n
theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity
theorem rad_zero : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
theorem rad_sum : HasSum rad 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show ((1:ℝ)-1/2)⁻¹ = 2 by norm_num] at h
  exact h

def readsN (L k r : ℕ) := 2^(L + k + 3*r)
theorem reads_pos (L k r : ℕ) : 0 < readsN L k r := by unfold readsN; positivity
def rawEstimate (L k r : ℕ) (z : Grid.X) :=
  Grid.countOn k (readsN L k r) z / readsN L k r
def miss (p : Cube) (L k r : ℕ) :=
  {z | rad r < |rawEstimate L k r z - (p k : ℝ)|}

section
open Bits Grid

theorem bias_error (p : Cube) (L k r : ℕ) :
    (Grid.μ p).real (miss p L k r) ≤ rad L / 4 * rad k * rad r := by
  let N := readsN L k r
  let t := rad r
  let m := (p k).val
  let f := fun x => countOn k N x - N*m
  have hN : (0:ℝ) < N := by dsimp [N,readsN]; positivity
  have ht : 0 < t := by unfold t rad; positivity
  obtain ⟨R,hR⟩ := count_rep p k N
  have hf : Continuous f := R.cont
  have hnorm : (∫ x, (f x)^2 ∂μ p) = N * var (p k) := R.norm.trans hR
  have hif : Integrable (fun x => (f x)^2) (μ p) :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : miss p L k r = {x | N*t < |f x|} := by
    ext x
    have h : f x = N * (rawEstimate L k r x - m) := by
      unfold f rawEstimate
      rw [mul_sub,mul_div_cancel₀ _ hN.ne']
    rw [Set.mem_setOf_eq,h,abs_mul,abs_of_pos hN]
    exact ⟨fun h => mul_lt_mul_of_pos_left h hN,fun h => lt_of_mul_lt_mul_left h hN.le⟩
  have hm : MeasurableSet (miss p L k r) := by
    rw [heq]
    exact measurableSet_lt measurable_const hf.abs.measurable
  have hh : (miss p L k r).indicator (fun _ => (N*t)^2) ≤ fun x => (f x)^2 := by
    intro x
    by_cases h : x ∈ miss p L k r
    · rw [Set.indicator_of_mem h]
      rw [heq] at h
      exact (pow_le_pow_left₀ (by positivity) (le_of_lt (show N*t < |f x| from h)) 2).trans
        (le_of_eq (sq_abs _))
    · rw [Set.indicator_of_notMem h]
      exact sq_nonneg _
  have h1 := integral_mono ((integrable_const _).indicator hm) hif hh
  rw [integral_indicator_const _ hm,smul_eq_mul,hnorm] at h1
  have h2 : var (p k) ≤ 1/4 := by
    unfold var; nlinarith [sq_nonneg ((p k).val-1/2)]
  have hb : (N:ℝ) * t^2 * (rad L / 4 * rad k * rad r) = 1/4 := by
    unfold N t readsN rad
    push_cast
    simp only [one_div,inv_pow,pow_add,show 3*r = r*3 by omega,pow_mul]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (show 0 < ((N:ℝ)*t)^2 by positivity)
  apply h1.trans
  apply (mul_le_mul_of_nonneg_left h2 hN.le).trans
  rw [← hb]; exact le_of_eq (by ring)

theorem good_samples (p : Cube) :
    ∀ᵐ z ∂Grid.μ p, ∃ L, ∀ k r, |rawEstimate L k r z - (p k : ℝ)| ≤ rad r := by
  let E := {z | ¬∃ L, ∀ k r, |rawEstimate L k r z - (p k : ℝ)| ≤ rad r}
  have b (L : ℕ) : (Grid.μ p).real E ≤ rad L := by
    have h₁ (k : ℕ) : (Grid.μ p).real (⋃ r, miss p L k r) ≤ rad L / 2 * rad k := by
      refine (union_bound (bias_error p L k) (rad_sum.mul_left _)).trans ?_
      exact le_of_eq (by ring)
    have h₂ : E ⊆ ⋃ k, ⋃ r, miss p L k r := by
      intro z hz
      by_contra hc
      exact hz ⟨L,fun k r => le_of_not_gt fun h => hc (mem_iUnion.mpr
        ⟨k,mem_iUnion.mpr ⟨r,h⟩⟩)⟩
    exact (measureReal_mono h₂).trans ((union_bound h₁
      (rad_sum.mul_left _)).trans (le_of_eq (by ring)))
  rw [ae_iff,← measureReal_eq_zero_iff]
  exact le_antisymm (ge_of_tendsto rad_zero (Eventually.of_forall b)) measureReal_nonneg

end

def estimate (L k r : ℕ) (x : Tape) := rawEstimate L k r (address.array x)
def Names (p : Cube) (L : ℕ) (x : Tape) :=
  ∀ k r, |estimate L k r x - (p k : ℝ)| ≤ rad r

theorem names_ae (p : Cube) : ∀ᵐ x ∂law p, ∃ L, Names p L x :=
  (array_mp p).quasiMeasurePreserving.ae (good_samples p)

variable {A : Type} [Primcodable A]
theorem estimate_q (L : ℕ) {k r : A → ℕ} (hk : Primrec k) (hr : Primrec r) :
    QVal fun b x => estimate L (k b) (r b) x := by
  have h : Primrec fun b => readsN L (k b) (r b) := by unfold readsN; fun_prop
  have ht : Tab (fun b : A × ℕ => fun x =>
      address.array x ((0,b.2),(0,0),k b.1)) :=
    Tab.read (address.sample.comp (g := fun b : A × ℕ => (k b.1,b.2)) (by fun_prop))
  exact ((QVal.digit ht).sum h).div h (fun b => reads_pos _ _ _)

theorem rad_q {k : A → ℕ} (hk : Primrec k) : QVal fun a _ => rad (k a) := by
  apply ((QVal.ofNat (Primrec.const 1)).div (m := fun a => 2^k a) (by fun_prop)
    (by intro a; positivity)).of_eq
  intro a x
  simp [rad,div_pow]

theorem qadd {f g : A → Tape → ℝ} (hf : QVal f) (hg : QVal g) :
    QVal fun a x => f a x + g a x := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  exact ⟨_,hu.map₂ hv (h := fun t => plus t.1 t.2) (by unfold plus; fun_prop),
    fun _ _ => by rw [plus_value,h,h']⟩

theorem qmul {f g : A → Tape → ℝ} (hf : QVal f) (hg : QVal g) :
    QVal fun a x => f a x * g a x := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  let m := fun t : Ratio × Ratio => (t.1.1*t.2.1,t.1.2*t.2.2+t.1.2+t.2.2)
  refine ⟨_,hu.map₂ hv (h := m) (by unfold m; fun_prop),fun a x => ?_⟩
  dsimp only
  rw [← h,← h']
  simp only [m,value]
  push_cast
  rw [show ((u a x).2:ℝ)*(v a x).2+(u a x).2+(v a x).2+1 =
    ((u a x).2+1:ℝ)*((v a x).2+1:ℝ) by ring]
  field_simp

end FourDNC
end
