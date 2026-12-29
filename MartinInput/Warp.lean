-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Tails

/-! # Order-preserving changes on row intervals

Each change admits a closed graph relation, with a Borel choice defined
on every raw matrix. Order and uniqueness are required only when one of
the two related pairs has regular rows. Disjoint successive intervals
preserve this condition under composition.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Rows
open Least Cuts
variable {I : Type} [LinearOrder I] {l k u : I} {z m : Mat I}

def Reg (m : Mat I) := ∀ i, Regular (row i m)

theorem Reg.splice {m z : Mat I} (hm : Reg m) (hz : Reg z) (i : I) : Reg (Rows.splice i m z) := by
  intro j
  rw [row_splice]
  split
  · exact hm j
  · exact hz j

variable [Countable I]

omit [LinearOrder I] in
theorem reg_ae : ∀ᵐ m ∂law I, Reg m :=
  ae_all_iff.mpr fun i => (row_pmp i).quasiMeasurePreserving.ae (p := Regular) regular_ae

structure Warp (l u : I) (d : Mat I → ℝ) where
  le : l ≤ u
  R : Set (Mat I × Mat I)
  T : Mat I → Mat I
  closed : IsClosed R
  meas : Measurable T
  hit : ∀ z, (T z,z) ∈ R
  fixed : ∀ ⦃m z⦄, (m,z) ∈ R → ∀ j, j < l ∨ u ≤ j → row j m = row j z
  adapted : ∀ ⦃i z z'⦄, pre i z = pre i z' → pre i (T z) = pre i (T z')
  unique : ∀ ⦃m z m'⦄, Reg m → Reg z → (m,z) ∈ R → (m',z) ∈ R → m' = m
  strict : ∀ ⦃m z m' z'⦄, Reg m → Reg z → (m,z) ∈ R → (m',z') ∈ R →
    ∀ ⦃j⦄, pre j z' = pre j z → Before (row j z') (row j z) →
      pre j m' = pre j m ∧ Before (row j m') (row j m)
  weight : IsLocallyConstant d
  past : Past u d
  test : ∀ ⦃i⦄, i ≤ l → ∀ ⦃g : Mat I → ℝ⦄, TestFn g → ∀ x,
    mean i (fun z => g (T z)) x = mean i (fun m => d m * g m) x

namespace Warp
variable {a b d : Mat I → ℝ}

omit [Countable I] in
theorem earlier (W : Warp l u d) (h : (m,z) ∈ W.R) : pre l m = pre l z :=
  pre_eq.mpr fun _ hj => W.fixed h _ (.inl hj)

omit [Countable I] in
theorem splice_of (W : Warp l u d) (h : (m,z) ∈ W.R) : splice u m z = m := by
  apply ext
  intro j
  rw [row_splice]
  split
  · rfl
  next hj => exact (W.fixed h _ (.inr (le_of_not_gt hj))).symm

omit [Countable I] in
theorem later (W : Warp l u d) (m z : Mat I) :
    W.T (splice l m z) = splice u (W.T (splice l m z)) z := by
  apply ext
  intro j
  rw [row_splice]
  split
  · rfl
  next hj =>
    have hj' := le_of_not_gt hj
    rw [W.fixed (W.hit _) j (.inr hj'),row_splice,if_neg (W.le.trans hj').not_gt]

theorem total (W : Warp l u d) {g : Mat I → ℝ} (hg : TestFn g) :
    (∫ z, g (W.T z) ∂law I) = ∫ m, d m * g m ∂law I := by
  rw [mean_int l (hg.comp W.meas),mean_int l ((TestFn.lc W.weight).mul hg)]
  exact integral_congr_ae (Eventually.of_forall (W.test le_rfl hg))

def trivial (h : l ≤ u) : Warp l u (fun _ => 1) where
  le := h
  R := {p | p.1 = p.2}
  T := id
  closed := isClosed_eq continuous_fst continuous_snd
  meas := measurable_id
  hit := fun _ => rfl
  fixed := by
    intro m z he j _
    exact congrArg _ (show m = z from he)
  adapted := by intro _ _ _ h; exact h
  unique := by
    intro m z m' _ _ he he'
    exact (show m' = z from he').trans (show m = z from he).symm
  strict := by
    intro m z m' z' _ _ he he' j hj hl
    rw [show m = z from he,show m' = z' from he']
    exact ⟨hj,hl⟩
  weight := IsLocallyConstant.const _
  past := fun _ _ _ => rfl
  test := by intro _ _ _ _ _; simp

omit [Countable I] in
theorem middle (V : Warp l k a) (W : Warp k u b) {y : Mat I}
    (hv : (y,z) ∈ V.R) (hw : (m,y) ∈ W.R) : y = splice k m z := by
  apply ext
  intro j
  rw [row_splice]
  split
  next hj => exact (W.fixed hw j (.inl hj)).symm
  next hj => exact V.fixed hv j (.inr (le_of_not_gt hj))

def chain (V : Warp l k a) (W : Warp k u b)
    (he : ∀ m, a m * b m = d m) : Warp l u d where
  le := V.le.trans W.le
  R := {p | ∃ y, (y,p.2) ∈ V.R ∧ (p.1,y) ∈ W.R}
  T := W.T ∘ V.T
  closed := by
    apply closed_exists (S := {q : (Mat I × Mat I) × Mat I |
      (q.2,q.1.2) ∈ V.R ∧ (q.1.1,q.2) ∈ W.R})
    rw [setOf_and]
    exact (V.closed.preimage (continuous_snd.prodMk continuous_fst.snd)).inter
      (W.closed.preimage (continuous_fst.fst.prodMk continuous_snd))
  meas := W.meas.comp V.meas
  hit := fun z => ⟨_,V.hit z,W.hit _⟩
  fixed := by
    rintro m z ⟨y,hv,hw⟩ j (hj|hj)
    · exact (W.fixed hw _ (.inl (hj.trans_le V.le))).trans (V.fixed hv _ (.inl hj))
    · exact (W.fixed hw _ (.inr hj)).trans (V.fixed hv _ (.inr (W.le.trans hj)))
  adapted := by intro i z z' h; exact W.adapted (V.adapted h)
  unique := by
    rintro m z m' hm hz ⟨y,hv,hw⟩ ⟨y',hv',hw'⟩
    have hy : Reg y := (middle V W hv hw).symm ▸ hm.splice hz k
    obtain rfl := V.unique hy hz hv hv'
    exact W.unique hm hy hw hw'
  strict := by
    rintro m z m' z' hm hz ⟨y,hv,hw⟩ ⟨y',hv',hw'⟩ j hj hl
    have hy : Reg y := (middle V W hv hw).symm ▸ hm.splice hz k
    obtain ⟨he,hb⟩ := V.strict hy hz hv hv' hj hl
    exact W.strict hm hy hw hw' he hb
  weight := by
    rw [← funext he]
    exact V.weight.comp₂ W.weight (· * ·)
  past := by
    intro m z h
    rw [← he,← he,V.past.mono W.le h,W.past h]
  test := by
    intro i hi g hg x
    simp only [Function.comp_apply]
    rw [V.test hi (hg.comp W.meas)]
    have he' : (fun m => a m * g (W.T m)) = fun m => a (W.T m) * g (W.T m) :=
      funext fun m => by rw [V.past (W.earlier (W.hit m))]
    rw [he',W.test (hi.trans V.le) ((TestFn.lc V.weight).mul hg)]
    congr 1
    funext m
    rw [← he]
    ring

#print axioms chain
end Warp
end Rows

end Martin
end
