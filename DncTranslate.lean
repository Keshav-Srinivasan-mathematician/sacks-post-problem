import DncArray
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
open Nat.Partrec

/-! The uniform translator from the two independent tracks. The underlying
library and majority argument make no enumeration assumption on f. -/

structure Translator (p : Cube) (f : Tape → Tape) where
  K : Set Tape
  meas : MeasurableSet K
  bound : (law p).real Kᶜ ≤ 8*η/3
  L : ℕ → O → O
  codes : ℕ → Code
  pr : Primrec codes
  code_ok : ∀ i, represents (codes i) (L i)
  works : ∀ i x, x ∈ K → moveRow i x ∈ K →
    L i (given (augmented f x)) = given (augmented f (moveRow i x))

theorem translate (p : Cube) {f : Tape → Tape} (hf : Measurable f) (hi : Global f) :
    Nonempty (Translator p f) := by
  have hinv := Four.enough address (V := f) hi
  obtain ⟨n,C,K,hc,hk,hs,h⟩ := address.library.table
    (hf.comp address.tapeCont.measurable) (address.library.cover hinv (Grid.μ p))
    (Grid.good code p)
  obtain ⟨w,hw,hw'⟩ := address.program_code n hc
  refine ⟨address.array ⁻¹' K,hk.preimage address.arrayCont.measurable,?_,
    address.library.program n C,w,hw,hw',?_⟩
  · rw [← preimage_compl,(array_mp p).measureReal_preimage hk.compl.nullMeasurableSet]
    exact hs
  · intro i x hx hy
    have hy' : Address.src (c := code) i (address.array x) ∈ K := by
      simpa only [mem_preimage,moveRow,Address.array_tape] using hy
    have hh := h i (address.array x) hx (by
      change act (Grid.T code) (Grid.words i) (address.array x) ∈ K
      rw [Grid.do_word]
      exact hy')
    change address.library.program n C i (given (augmented f (address.tape (address.array x)))) =
      given (augmented f (address.tape (act (Grid.T code) (Grid.words i) (address.array x)))) at hh
    rw [Grid.do_word,Address.tape_array] at hh
    exact hh

variable {p : Cube} {f : Tape → Tape}

theorem Translator.small (D : Translator p f) : (law p).real D.Kᶜ < 1/100000 :=
  D.bound.trans_lt (by norm_num [η])

theorem Translator.observe (D : Translator p f) {A : Type} [Primcodable A]
    {i : A → ℕ} {t : A → Test} (hi : Primrec i) (ht : Primrec t) :
    Search fun a x => yes (D.L (i a) (given x)) (t a) := by
  have hr : Positive fun a : A × Atom => fun z =>
      D.L (i a.1) z a.2.1 = some a.2.2 :=
    (accept_pos (D.pr.comp (hi.comp Primrec.fst)) Primrec.snd).iff
      (fun a z => D.code_ok _ a.2 z)
  exact ⟨_,(pos_test ht).subst (F := fun a => D.L (i a)) hr,fun _ _ => Iff.rfl⟩

/-! One uniform list size for the high precision and reconstruction rounds. -/
def width (n : ℕ) := 2^(n+40)
@[fun_prop] theorem width_pr : Primrec width := by unfold width; fun_prop
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

def deviationSet (p : Cube) (E : ℕ → Set Tape) :=
  ⋃ n, tail (law p) (sample (width n)) (E n) (1/10000)

theorem sample_small (p : Cube) {E : ℕ → Set Tape} (he : ∀ n, MeasurableSet (E n)) :
    (law p).real (deviationSet p E) ≤ 1/4096 := by
  have hb : ∀ n, (law p).real (tail (law p) (sample (width n)) (E n) (1/10000)) ≤
      (1/8192:ℝ) * (1/2)^n := by
    intro n
    have h := deviation (sample_meas _) (sample_var p (width_pos n)) (he n)
      (show (0:ℝ) < 1/10000 by norm_num)
    have h' : 4 * (law p).real (E n) * (1 - (law p).real (E n)) ≤ 1 := by
      nlinarith [sq_nonneg (2 * (law p).real (E n) - 1)]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (1/10000)^2 by norm_num)
    apply h.trans
    apply (div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)).trans
    unfold width
    push_cast
    rw [pow_add,div_pow,one_pow]
    field_simp
    norm_num
    linarith [show (0:ℝ) < ((2:ℝ)^n)⁻¹ by positivity]
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (union_bound hb (hs.mul_left (1/8192))).trans (by norm_num)

theorem accurate {E : ℕ → Set Tape} {x : Tape} (h : x ∉ deviationSet p E) (n : ℕ) :
    |freq (sample (width n)) (E n) x - (law p).real (E n)| < 1/10000 :=
  lt_of_not_ge fun hn => h (mem_iUnion.mpr ⟨n,hn⟩)

theorem rare {E : ℕ → Set Tape} {x : Tape} (h : x ∉ deviationSet p E) (n : ℕ)
    (he : (law p).real (E n) < 31/1000) :
    16 * (hits (sample (width n)) (E n) x).card < width n := by
  have hh := (abs_lt.mp (accurate h n)).2
  have hw : (0:ℝ) < width n := by exact_mod_cast width_pos n
  have hf : freq (sample (width n)) (E n) x < 1/16 := by linarith
  have ht := (div_lt_iff₀ hw).mp hf
  have hu : (16:ℝ) * (hits (sample (width n)) (E n) x).card < width n := by linarith
  exact_mod_cast hu

def low (f : Tape → Tape) := {x | degree (f x) ≤ degree x}
def high (Φ : Numbering) (f : Tape → Tape) := {x | Avoid Φ x (augmented f x)}

theorem low_ergodic (p : Cube) {f : Tape → Tape} (hf : Measurable f) (hi : Global f) :
    (∀ᵐ x ∂law p, x ∈ low f) ∨ (∀ᵐ x ∂law p, x ∉ low f) := by
  have e : ∀ x, x ∈ low f ↔ degree (augmented f x) ≤ degree x := by
    intro x
    simp only [low,mem_setOf_eq,augmented,join_le,le_refl,true_and]
  apply zero_one p (measurable_le hf measurable_id)
  intro i x
  change moveRow i x ∈ low f ↔ x ∈ low f
  rw [e,e,← hi.move,row_degree]

theorem high_ergodic (Φ : Numbering) (p : Cube) {f : Tape → Tape} (hf : Measurable f)
    (hi : Global f) :
    (∀ᵐ x ∂law p, x ∈ high Φ f) ∨ (∀ᵐ x ∂law p, x ∉ high Φ f) := by
  apply zero_one p (measurable_avoid Φ measurable_id (measurable_aug hf))
  intro i x
  exact ⟨fun h => (Avoid.down h (row_degree i x).ge).up (hi.move i x).ge,
         fun h => (Avoid.down h (row_degree i x).le).up (hi.move i x).le⟩

end FourDNC
end
