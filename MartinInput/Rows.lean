-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Avoid
import RowShift

/-! # Countably many rows of fair bits

Row replacement and fresh tails are computed by coordinate projections
of independent samples. Projection to an initial segment preserves
random minima on a cone.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1000

abbrev Pos (I : Type) := I ×ₗ ℕ
abbrev Mat (I : Type) := Cube (Pos I)
instance posCountable (I : Type) [Countable I] : Countable (Pos I) :=
  (ofLex : Pos I ≃ I × ℕ).injective.countable

namespace Rows
open Least ML OpenCodes

variable {I J L : Type}

def row (i : I) (m : Mat I) : Tape := fun k => m (toLex (i,k))

@[ext] theorem ext {x y : Mat I} (h : ∀ i, row i x = row i y) : x = y := by
  funext p
  exact congrFun (h (ofLex p).1) (ofLex p).2

theorem row_ct (i : I) : Continuous (row i) := continuous_pi fun _ => continuous_apply _

variable [Countable I] [Countable J] [Countable L]

abbrev law (I : Type) := fair (Pos I)

theorem factor {f : Cube J → Cube I} (h : Continuous f) (hs : Function.Surjective f)
    (ha : ∀ x y, f (plus x y) = plus (f x) (f y)) :
    MeasurePreserving f (fair J) (fair I) := by
  refine pmp_fair h.measurable fun s hn => ?_
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨x,hx⟩ := hs (RandomJoin.singleton i)
  refine pmp_cancel (pmp_plus x) ((char_ct s).comp h).measurable ?_
  intro y
  rw [ha,hx,char_flip,if_pos hi]

theorem factor₂ {f : Cube J × Cube L → Cube I} (h : Continuous f) (hs : Function.Surjective f)
    (ha : ∀ x y, f (plus x.1 y.1,plus x.2 y.2) = plus (f x) (f y)) :
    MeasurePreserving f ((fair J).prod (fair L)) (fair I) := by
  refine pmp_fair h.measurable fun s hn => ?_
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨x,hx⟩ := hs (RandomJoin.singleton i)
  refine pmp_cancel ((pmp_plus x.1).prod (pmp_plus x.2)) ((char_ct s).comp h).measurable ?_
  intro y
  change char s (f (plus x.1 y.1,plus x.2 y.2)) = _
  rw [ha x y,hx,char_flip,if_pos hi]

theorem row_pmp (i : I) : MeasurePreserving (row i) (law I) coin :=
  factor (row_ct _) (fun u => ⟨fun p => u (ofLex p).2,rfl⟩) fun _ _ => rfl

def put (i : I) (m : Mat I) (u : Tape) : Mat I :=
  fun p => if (ofLex p).1 = i then u (ofLex p).2 else m p

omit [Countable I] in
@[simp] theorem row_put (i j : I) (m : Mat I) (u : Tape) :
    row j (put i m u) = if j = i then u else row j m := by
  by_cases h : j = i <;> funext n <;> simp [row,put,h]

omit [Countable I] in
@[simp] theorem put_row (i : I) (m : Mat I) : put i m (row i m) = m := by
  apply ext
  intro j
  by_cases h : j = i <;> simp [h]

omit [Countable I] in
@[simp] theorem put_put (i : I) (m : Mat I) (u v : Tape) :
    put i (put i m u) v = put i m v := by
  funext p
  unfold put
  split <;> rfl

omit [Countable I] in
theorem put_ct (i : I) : Continuous (fun p : Mat I × Tape => put i p.1 p.2) := by
  apply continuous_pi
  intro p
  unfold put
  by_cases h : (ofLex p).1 = i
  · simp only [if_pos h]; exact (continuous_apply _).comp continuous_snd
  · simp only [if_neg h]; exact (continuous_apply _).comp continuous_fst

theorem put_pmp (i : I) :
    MeasurePreserving (fun q : Mat I × Tape => put i q.1 q.2) ((law I).prod coin) (law I) := by
  refine factor₂ (put_ct _) (fun m => ⟨(m,row i m),put_row i m⟩) ?_
  intro x y
  funext p
  by_cases h : (ofLex p).1 = i <;> simp [put,plus,h]

variable [LinearOrder I]

omit [Countable I] in
theorem before_iff {x y : Mat I} :
    Before x y ↔ ∃ i, (∀ j < i, row j x = row j y) ∧ Before (row i x) (row i y) := by
  constructor
  · rintro ⟨p,h,hx,hy⟩
    refine ⟨(ofLex p).1,fun j hj => funext fun n =>
      h (toLex (j,n)) (Prod.Lex.lt_iff.mpr (.inl hj)), (ofLex p).2,?_,hx,hy⟩
    exact fun n hn => h _ (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,hn⟩))
  · rintro ⟨i,h,n,hn,hx,hy⟩
    refine ⟨toLex (i,n),?_,hx,hy⟩
    intro p hp
    rcases Prod.Lex.lt_iff.mp hp with he|⟨he,he'⟩
    · exact congrFun (h _ he) (ofLex p).2
    change (ofLex p).1 = i at he
    have h' := hn (ofLex p).2 he'
    rw [← he] at h'
    exact h'

def pre (i : I) (m : Mat I) : Mat (Iio i) :=
  fun p => m (toLex ((ofLex p).1.val,(ofLex p).2))

omit [Countable I] in
theorem pre_ct (i : I) : Continuous (pre i) := continuous_pi fun _ => continuous_apply _

omit [Countable I] in
theorem pre_eq {i : I} {m z : Mat I} :
    pre i m = pre i z ↔ ∀ j < i, row j m = row j z := by
  constructor
  · exact fun h j hj => congrArg (row (⟨j,hj⟩ : Iio i)) h
  · exact fun h => ext fun j => h j j.property

def mix (i : I) (a : Mat (Iio i)) (z : Mat I) : Mat I :=
  fun p => if h : (ofLex p).1 < i then a (toLex (⟨(ofLex p).1,h⟩,(ofLex p).2)) else z p

omit [Countable I] in
@[simp] theorem pre_mix (i : I) (a : Mat (Iio i)) (z) : pre i (mix i a z) = a := by
  funext p
  simp only [pre,mix,ofLex_toLex,dif_pos (show (ofLex p).1.val < i from (ofLex p).1.property),Subtype.coe_eta,Prod.mk.eta,toLex_ofLex]

omit [Countable I] in
@[simp] theorem mix_pre (i : I) (m) : mix i (pre i m) m = m := by
  funext p
  simp [pre,mix]

omit [Countable I] in
theorem mix_ct (i : I) : Continuous (fun q : Mat (Iio i) × Mat I => mix i q.1 q.2) := by
  apply continuous_pi
  intro p
  unfold mix
  by_cases h : (ofLex p).1 < i
  · simp only [dif_pos h]; exact (continuous_apply _).comp continuous_fst
  · simp only [dif_neg h]; exact (continuous_apply _).comp continuous_snd

theorem pre_pmp (i : I) : MeasurePreserving (pre i) (law I) (law (Iio i)) :=
  factor (pre_ct _) (fun a => ⟨mix i a (fun _ => false),pre_mix _ _ _⟩) fun _ _ => rfl

theorem mix_pmp (i : I) :
    MeasurePreserving (fun q : Mat (Iio i) × Mat I => mix i q.1 q.2)
      ((law (Iio i)).prod (law I)) (law I) := by
  refine factor₂ (mix_ct _) (fun m => ⟨(pre i m,m),mix_pre i m⟩) ?_
  intro x y
  funext p
  by_cases h : (ofLex p).1 < i <;> simp [mix,plus,h]

omit [Countable I] in
theorem pre_before {i : I} {x y : Mat I} (h : Before (pre i x) (pre i y)) : Before x y := by
  obtain ⟨j,hj,h'⟩ := before_iff.mp h
  exact before_iff.mpr ⟨j,fun k hk => hj ⟨k,lt_trans hk j.property⟩ hk,h'⟩

theorem pre_mark (i : I) :
    Cone fun x => ∀ m : Mat I, Mark x m → Mark x (pre i m) := by
  let K := {p : Tape × Mat (Iio i) | ∃ y : Mat I, y ∈ closed p.1 ∧ pre i y = p.2}
  have hk : IsClosed K := by
    apply closed_exists (S := {p : (Tape × Mat (Iio i)) × Mat I |
      p.2 ∈ closed p.1.1 ∧ pre i p.2 = p.1.2})
    rw [setOf_and]
    exact (joint_closed.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (isClosed_eq ((pre_ct i).comp continuous_snd) continuous_fst.snd)
  apply ((good_map _ _ (pre_ct i) (pre_pmp i)).and (Mark.of_family hk)).mono
  rintro x ⟨hx,hx'⟩ m ⟨hg,c,hc,hm⟩
  refine hx' c hc _ (hx _ hg) ⟨⟨m,hm.1,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩ h
  exact hm.2 _ hy (pre_before h)

#print axioms pre_mark
end Rows

end Martin
end
