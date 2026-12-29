import DncAvoid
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

open Effective.Coordinates

/-! The product law and the four fixed permutations on ordinary tapes. -/

def law (p : Cube) : Measure Tape := (Grid.μ p).map address.tape
theorem tape_mp (p : Cube) : MeasurePreserving address.tape (Grid.μ p) (law p) :=
  ⟨address.tapeCont.measurable,rfl⟩
instance prob_law (p : Cube) : IsProbabilityMeasure (law p) :=
  ⟨by rw [law,Measure.map_apply address.tapeCont.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem array_mp (p : Cube) : MeasurePreserving address.array (law p) (Grid.μ p) := by
  refine ⟨address.arrayCont.measurable,?_⟩
  rw [law,Measure.map_map address.arrayCont.measurable address.tapeCont.measurable,
    show address.array ∘ address.tape = id from funext address.array_tape,Measure.map_id]

theorem law_cont {E : Set Tape} (h : IsClopen E) :
    Continuous fun p => (law p).real E := by
  have he := Grid.cont _ (h.preimage address.tapeCont)
  simpa only [fun p => (tape_mp p).measureReal_preimage h.isOpen.measurableSet.nullMeasurableSet]
    using he

def gen (b z : Bool) := Four.perm address b (Four.gen z)

theorem gen_pr (b z : Bool) : Primrec (gen b z) ∧ Primrec (gen b z).symm :=
  ⟨Four.perm_pr b _,by rw [gen,Four.back]; exact Four.perm_pr _ _⟩

theorem gen_degree (b z : Bool) (x : Tape) : degree (x ∘ gen b z) = degree x := by
  apply Oracle.eq_iff.mpr
  refine ⟨reducible.reindex x (gen_pr b z).1,?_⟩
  have h := reducible.reindex (x ∘ gen b z) (gen_pr b z).2
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using h

/-- Invariance of the joined output, requiring no uniformity of reductions. -/
def Symmetry (B : Tape) (f : Tape → Tape) : Prop :=
  ∀ x, degree B ≤ degree x → ∀ b z,
    degree (augmented f x) = degree (augmented f (x ∘ gen b z))

def Global (f : Tape → Tape) : Prop :=
  ∀ b z x, degree (augmented f x) = degree (augmented f (x ∘ gen b z))

def moveRow (i : ℕ) (x : Tape) :=
  address.tape (Address.src (c := code) i (address.array x))

theorem moved (i : ℕ) (x : Grid.X) :
    moveRow i (address.tape x) = address.tape (Address.src (c := code) i x) := by
  simp only [moveRow,Address.array_tape]

@[simp] theorem move_invol (i : ℕ) (x : Tape) : moveRow i (moveRow i x) = x := by
  simp only [moveRow,Address.array_tape]
  have e : ∀ z : Grid.X, Address.src (c := code) i (Address.src (c := code) i z) = z := by
    intro z; funext j
    change z (Grid.turn code i (Grid.turn code i j.1),j.2) = z j
    rw [Grid.turn_twice]
  rw [e,Address.tape_array]

theorem row_mp (p : Cube) (i : ℕ) : MeasurePreserving (moveRow i) (law p) (law p) :=
  (tape_mp p).comp ((Bits.move_pmp (Grid.bias p) (Grid.first (Grid.turn code i))
    (fun _ => rfl)).comp (array_mp p))

theorem row_degree (i : ℕ) (x : Tape) : degree (moveRow i x) = degree x := by
  have h : ∀ z, degree (moveRow i z) ≤ degree z := by
    intro z
    apply Oracle.le_iff.mpr
    exact reducible.reindex z (address.shift.comp
      (g := fun n => (i,n)) (by fun_prop))
  exact le_antisymm (h x) (by simpa only [move_invol] using h (moveRow i x))

theorem Global.move {f : Tape → Tape} (hf : Global f) (i : ℕ) (x : Tape) :
    degree (augmented f x) = degree (augmented f (moveRow i x)) := by
  let r := fun z => degree (augmented f (address.tape z))
  have h : ∀ l z, r z = r (Grid.T code l z) := by
    apply Four.gen_all (r := r) code false
    intro a z
    exact (hf false a (address.tape z)).trans
      (congrArg (fun t => degree (augmented f t)) (Four.tape_action address false _ _))
  have all : ∀ w : List Grid.Letter, ∀ z, r z = r (act (Grid.T code) w z) := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons l w ih => exact fun z => (h l z).trans (ih _)
  have ht := all (Grid.words i) (address.array x)
  rw [Grid.do_word] at ht
  simpa only [r,Address.tape_array] using ht

def sample (d : ℕ) (i : Fin d) := moveRow i.val

theorem sample_meas (d : ℕ) (i : Fin d) : Measurable (sample d i) :=
  (row_mp (fun _ => ⟨0,le_rfl,zero_le_one⟩) i).measurable

theorem sample_var (p : Cube) {d : ℕ} (hd : 0 < d) :
    varianceBound (law p) (sample d) := by
  intro E he
  let F := address.tape ⁻¹' E
  let S := fun i : Fin d => Bits.move ((Grid.left code p d).e i)
  have eq : (Grid.μ p).real F = (law p).real E :=
    (tape_mp p).measureReal_preimage he.nullMeasurableSet
  have hh : ∀ x, freq (sample d) E (address.tape x) = freq S F x := by
    intro x
    have h : hits (sample d) E (address.tape x) = hits S F x := by
      ext i
      simp only [mem_hits,sample,moved]
      rfl
    rw [freq,h]; rfl
  have hmeas : Measurable (fun x => (freq (sample d) E x - (law p).real E)^2) :=
    ((meas_freq (sample_meas _) he).sub measurable_const).pow_const _
  have H : Integrable (fun x => (freq S F x - (Grid.μ p).real F)^2) (Grid.μ p) ∧
      ∫ x, (freq S F x - (Grid.μ p).real F)^2 ∂Grid.μ p ≤
        4 * (Grid.μ p).real F * (1 - (Grid.μ p).real F) / d :=
    (Grid.left code p d).variance hd F (he.preimage address.tapeCont.measurable)
  rw [eq] at H
  constructor
  · apply (integrable_map_measure hmeas.aestronglyMeasurable
      address.tapeCont.measurable.aemeasurable).mpr
    simpa only [Function.comp_def,hh] using H.1
  · refine (integral_map (μ := Grid.μ p) address.tapeCont.measurable.aemeasurable
      hmeas.aestronglyMeasurable).le.trans ?_
    simp only [hh]; exact H.2

/-- Invariance under every row exchange forces probability zero or one. -/
theorem zero_one (p : Cube) {E : Set Tape} (he : MeasurableSet E)
    (hi : ∀ i x, moveRow i x ∈ E ↔ x ∈ E) :
    (∀ᵐ x ∂law p, x ∈ E) ∨ (∀ᵐ x ∂law p, x ∉ E) := by
  let q := (law p).real E
  have h := (sample_var p (by decide : 0 < 5) E he).2
  have eq : (fun x => (freq (sample 5) E x - q)^2) =
      (fun x => q^2 + E.indicator (fun _ => 1 - 2*q) x) := by
    funext x
    by_cases hx : x ∈ E
    · have e : hits (sample 5) E x = Finset.univ := by
        ext i; simp [sample,hi,hx]
      simp only [freq,e,Finset.card_univ,Fintype.card_fin,Pi.add_apply,indicator_of_mem hx]
      norm_num; ring
    · have e : hits (sample 5) E x = ∅ := by ext i; simp [sample,hi,hx]
      simp [freq,e,hx]
  change ∫ x, (freq (sample 5) E x - q)^2 ∂law p ≤ 4*q*(1-q)/5 at h
  rw [eq,integral_add (integrable_const (q^2)) ((integrable_const (1-2*q)).indicator he),
    integral_const,integral_indicator_const _ he,smul_eq_mul,smul_eq_mul] at h
  have hq : 0 ≤ q := measureReal_nonneg
  have h1 : q ≤ 1 := (measureReal_mono (subset_univ E)).trans (le_of_eq measureReal_univ_eq_one)
  have e : q * (1-q) ≤ 0 := by
    simp only [measureReal_univ_eq_one,one_mul] at h
    change q^2 + q*(1-2*q) ≤ _ at h
    linarith
  rcases le_or_gt q 0 with h₀|h₀
  · right
    rw [ae_iff,show {x | ¬ x ∉ E} = E by ext; simp]
    exact (measureReal_eq_zero_iff).mp (le_antisymm h₀ hq)
  · left
    rw [ae_iff,show {x | x ∉ E} = Eᶜ from rfl,← measureReal_eq_zero_iff,measureReal_compl he,
      measureReal_univ_eq_one]
    exact le_antisymm (nonpos_of_mul_nonpos_right e h₀) (sub_nonneg.mpr h1)

end FourDNC
end
