-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Collision
import Mathlib.SetTheory.Ordinal.Basic

/-! # Borel images of random minima avoid a stable field

For a countable well-order of rows, any fixed Borel readout of a
random minimum avoids the given countable field on a cone. The induction
is on the order type. First remove all atoms visible from a proper
initial segment. At a limit stage, give the remaining labels a diffuse
extension and use the infinite triangular change of coordinates.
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
open Mark
variable {I : Type} [Countable I] [LinearOrder I] {f : Mat I → Tape}

def residual (f : Mat I → Tape) := {m | ∀ i, Thin f i m}

theorem residual_meas (hf : Measurable f) : MeasurableSet (residual f) := by
  rw [residual,setOf_forall]
  exact MeasurableSet.iInter (thin_meas hf)

omit [LinearOrder I] in
theorem embed (I : Type) [Countable I] :
    ∃ e : Mat I → Tape, Continuous e ∧ Function.Injective e := by
  obtain ⟨a,ha⟩ := Countable.exists_injective_nat (Pos I)
  let e := fun m : Mat I => Function.extend a m (fun _ => false)
  have he : ∀ m k, e m (a k) = m k := fun m k => ha.extend_apply _ _ _
  refine ⟨e,continuous_pi fun n => ?_,?_⟩
  · by_cases h : ∃ k, a k = n
    · obtain ⟨k,rfl⟩ := h
      simp only [he]
      exact continuous_apply _
    · simp only [e,Function.extend,dif_neg h]
      exact continuous_const
  · intro m z h
    exact funext fun k => (he m k).symm.trans ((congrFun h _).trans (he z k))

theorem injective_diffuse {e : Mat I → Tape} (he : Function.Injective e) : Diffuse e := by
  intro i m y
  by_cases h : ∃ z, e z = y
  · obtain ⟨z,rfl⟩ := h
    have h₀ : law I (row i ⁻¹' {row i z}) = 0 :=
      ((row_pmp i).measure_preimage (measurableSet_singleton _).nullMeasurableSet).trans
        (measure_singleton _)
    apply measure_mono_null _ h₀
    intro w hw
    have ht := congrArg (row i) (he (show e (splice i m w) = e z from hw))
    simpa [row_splice] using ht
  · exact measure_mono_null (t := ∅)
      (fun w hw => (h ⟨splice i m w,hw⟩).elim) measure_empty

theorem diffuse_extension (hf : Measurable f) :
    ∃ g, Measurable g ∧ Diffuse g ∧ ∀ m ∈ residual f, g m = id (f m) := by
  obtain ⟨e,hc,hi⟩ := embed I
  let g := fun m => if m ∈ residual f then f m else e m
  refine ⟨g,Measurable.ite (residual_meas hf) hf hc.measurable,?_,fun _ h => if_pos h⟩
  intro i m y
  let S := {w | splice i m w ∈ residual f ∧ f (splice i m w) = y}
  have hs : law I S = 0 := by
    by_cases hn : S.Nonempty
    · obtain ⟨w,hw,he⟩ := hn
      have ht := hw i
      unfold Thin at ht
      rw [pre_splice,he] at ht
      exact measure_mono_null (fun _ h => h.2) ht
    · rw [not_nonempty_iff_eq_empty.mp hn,measure_empty]
  apply measure_mono_null _ (measure_union_null hs (injective_diffuse hi i m y))
  intro w hw
  change (if splice i m w ∈ residual f then _ else _) = y at hw
  split at hw
  next h => exact Or.inl ⟨h,hw⟩
  next => exact Or.inr hw

variable {A : Field} [WellFoundedLT I]

def MarkGames (A : Field) :=
  ∀ (J : Type) [Countable J] [LinearOrder J] [WellFoundedLT J],
    ∀ g : Mat J → Tape, Measurable g → ∀ k, Decided (PointGame (Witness A g k))

theorem borel_games (ha : BorelField A) : MarkGames A :=
  fun _ _ _ _ _ hg k => point_decided (witness_meas ha hg k)

theorem safe_limit [Nonempty I] [NoMaxOrder I] (ih : ∀ i : I, Safe (Iio i) A)
    (hi : Invariant A) (hs : Stable A) (hc : Small A) (hd : MarkGames A) : Safe I A := by
  intro f hf
  have hb : Cone fun x => ∀ m, Mark x m → f m ∈ A x → m ∈ residual f :=
    (cone_all fun i => thin_on_cone i (ih i) hf).mono
      (fun _ hx m hm h i => hx i m hm h)
  obtain ⟨g,hg,hg',he⟩ := diffuse_extension hf
  obtain ⟨T,hT⟩ := Trials.exists_good hg hg'
  exact change_excludes hi hs hc (hd I f hf) hb (T.diffuses hT he)

theorem safe_induction (hi : Invariant A) (hs : Stable A) (hc : Small A)
    (ha : Avoids A) (hd : MarkGames A) (o : Ordinal.{0}) :
    ∀ (J : Type) [Countable J] [LinearOrder J] [WellFoundedLT J],
      Ordinal.type ((· < ·) : J → J → Prop) = o → Safe J A := by
  induction o using Ordinal.induction with
  | _ o ih =>
    intro J _ _ _ he
    subst o
    have ht : ∀ i : J, Safe (Iio i) A := fun i =>
      ih _ (Ordinal.typein_lt_type ((· < ·) : J → J → Prop) i) _ rfl
    rcases isEmpty_or_nonempty J with h|h
    · exact safe_empty ha
    by_cases hx : ∃ i : J, ∀ j, j ≤ i
    · obtain ⟨i,hm⟩ := hx
      exact fun f hf => change_excludes hi hs hc (hd J f hf)
        (thin_on_cone i (ht i) hf) (last_diffuse hm hf)
    · push_neg at hx
      letI : NoMaxOrder J := ⟨hx⟩
      exact safe_limit ht hi hs hc hd

theorem safe (hi : Invariant A) (hs : Stable A) (hc : Small A)
    (ha : Avoids A) (hd : MarkGames A) : Safe I A :=
  safe_induction hi hs hc ha hd _ _ rfl

theorem borel_safe (hi : Invariant A) (hs : Stable A) (hc : Small A)
    (ha : Avoids A) (hb : BorelField A) : Safe I A :=
  safe hi hs hc ha (borel_games hb)

#print axioms safe
#print axioms borel_safe
end Rows

end Martin
end
