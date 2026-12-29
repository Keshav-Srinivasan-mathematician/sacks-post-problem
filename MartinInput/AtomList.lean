-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Rows

/-! # Listing atoms uniformly in a parameter

For each finite input cylinder, take the bitwise majority of an output
tape on that cylinder. Any atom has relative mass greater than one half
on some cylinder, so this list contains all the atoms, possibly together
with extra values.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace Cyl
abbrev Word := Σ n : ℕ, Fin n → Bool

def pad (s : Word) : Tape := fun i => if h : i < s.1 then s.2 ⟨i,h⟩ else false

def word (n : ℕ) (x : Tape) : Word := ⟨n,fun j => x j⟩

def cyl (s : Word) := cell s.1 (pad s)

theorem cyl_word (n x) : cyl (word n x) = cell n x :=
  Cyl.eq (show pad (word n x) ∈ cell n x by
    intro i hi
    simp [pad,word,hi])

theorem cyl_clopen (s) : IsClopen (cyl s) := cell_clopen _ _

variable {X : Type} [MeasurableSpace X]

def majority (f : X × Tape → Tape) (s : Word) (x : X) : Tape :=
  fun n => flag ((1/2:ℝ) * coin.real (cyl s) <
    coin.real ({r | f (x,r) n = true} ∩ cyl s))

theorem majority_meas {f : X × Tape → Tape} (hf : Measurable f) (s) :
    Measurable (majority f s) := by
  apply measurable_pi_lambda
  intro n
  apply measurable_to_bool
  have h : MeasurableSet {q : X × Tape | f q n = true ∧ q.2 ∈ cyl s} :=
    (((measurable_pi_apply n).comp hf) (measurableSet_singleton true)).inter
      ((cyl_clopen s).isOpen.measurableSet.preimage measurable_snd)
  have hc := ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (ν := coin) h)
  rw [show (fun x => majority f s x n) ⁻¹' {true} =
        {x | (1/2:ℝ) * coin.real (cyl s) < coin.real ({r | f (x,r) n = true} ∩ cyl s)}
      by ext x; simp [majority,flag]]
  exact measurableSet_lt (measurable_const (a := (1/2:ℝ) * coin.real (cyl s))) hc

theorem list_atom {f : X × Tape → Tape} (hf : Measurable f) (x : X) {y : Tape}
    (hp : coin {r | f (x,r) = y} ≠ 0) : ∃ s, majority f s x = y := by
  let S := {r | f (x,r) = y}
  have hs : MeasurableSet S :=
    (hf.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton y)
  obtain ⟨n,_,a,ha⟩ := big_cell hs hp (show 0 < (1/2:ℝ) by norm_num) (by norm_num) 0
  change (1/2:ℝ) * coin.real (cell n a) < coin.real (S ∩ cell n a) at ha
  refine ⟨word n a,funext fun j => ?_⟩
  let D := {r | f (x,r) j = true}
  simp only [majority,cyl_word]
  cases h : y j
  · have h' : D ∩ cell n a ⊆ cell n a \ S := by
      intro r hr
      refine ⟨hr.2,fun hr' => ?_⟩
      have he := congrFun (show f (x,r) = y from hr') j
      exact Bool.noConfusion ((show f (x,r) j = true from hr.1).symm.trans (he.trans h))
    have he := measureReal_inter_add_diff (μ := coin) (s := cell n a) hs
    rw [inter_comm] at he
    have hl : ¬ (1/2:ℝ) * coin.real (cell n a) < coin.real (D ∩ cell n a) := by
      linarith [measureReal_mono (μ := coin) h']
    exact if_neg hl
  · have h' : S ∩ cell n a ⊆ D ∩ cell n a := fun r hr =>
      ⟨(congrFun (show f (x,r) = y from hr.1) j).trans h,hr.2⟩
    exact if_pos (ha.trans_le (measureReal_mono h'))

theorem from_tape (I : Type) [Countable I] :
    ∃ f : Tape → Cube I, Continuous f ∧ MeasurePreserving f coin (fair I) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  let f := fun r : Tape => fun i => r (e i)
  have hc : Continuous f := continuous_pi fun i => continuous_apply _
  exact ⟨f,hc,Rows.factor hc (fun m => ⟨Function.extend e m (fun _ => false),
    funext fun i => he.extend_apply m _ i⟩) (fun _ _ => rfl)⟩

theorem atom_list {I : Type} [Countable I] {f : X × Cube I → Tape} (hf : Measurable f) :
    ∃ g : Word → X → Tape, (∀ s, Measurable (g s)) ∧
      ∀ x y, fair I {w | f (x,w) = y} ≠ 0 → ∃ s, g s x = y := by
  obtain ⟨e,_,he⟩ := from_tape I
  let F := fun q : X × Tape => f (q.1,e q.2)
  have hm : Measurable F := hf.comp (measurable_fst.prodMk (he.measurable.comp measurable_snd))
  refine ⟨majority F,majority_meas hm,fun x y h => list_atom hm x ?_⟩
  have hb : MeasurableSet {w | f (x,w) = y} :=
    (hf.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton y)
  exact (he.measure_preimage hb.nullMeasurableSet).trans_ne h

end Cyl

namespace Rows
variable {I : Type} [Countable I] [LinearOrder I] [WellFoundedLT I]
    {A : Field} {f : Mat I → Tape}

def Safe (I : Type) [Countable I] [LinearOrder I] [WellFoundedLT I] (A : Field) :=
  ∀ f : Mat I → Tape, Measurable f → Mark.Excludes A f

def Thin (f : Mat I → Tape) (i : I) (m : Mat I) :=
  law I {w | f (mix i (pre i m) w) = f m} = 0

omit [WellFoundedLT I] in
theorem thin_meas (hf : Measurable f) (i : I) : MeasurableSet {m | Thin f i m} := by
  have h : MeasurableSet {q : Mat I × Mat I | f (mix i (pre i q.1) q.2) = f q.1} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.preimage
      ((hf.comp ((mix_ct i).measurable.comp (((pre_ct i).measurable.comp measurable_fst).prodMk
        measurable_snd))).prodMk (hf.comp measurable_fst))
  exact (measurable_measure_prodMk_left (ν := law I) h) (measurableSet_singleton 0)

theorem thin_on_cone (i : I) (h : Safe (Iio i) A) (hf : Measurable f) :
    Cone fun x => ∀ m : Mat I, Mark x m → f m ∈ A x → Thin f i m := by
  obtain ⟨g,hg,hg'⟩ := Cyl.atom_list (hf.comp (mix_ct i).measurable)
  apply ((pre_mark i).and (cone_all fun s => h (g s) (hg s))).mono
  rintro x ⟨hx,hx'⟩ m hm hA
  by_contra hn
  obtain ⟨s,hs⟩ := hg' (pre i m) (f m) hn
  exact hx' s _ (hx m hm) (hs.symm ▸ hA)

#print axioms thin_on_cone
end Rows

end Martin
end
