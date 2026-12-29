import FourConeStatement
import DncPartI
import DncEndpoints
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


/-! Bridges to the explicit mathlib statements of the three cone results. -/

variable {B : Tape} {f : Tape → Tape}

theorem invariant_iff : InvariantOn B f ↔ FourStatement.Invariant B f :=
  ⟨fun h x y hx hy he => (bits_eq _ _).mpr (h x y hx hy ((bits_eq _ _).mp he)),
   fun h x y hx hy he => (bits_eq _ _).mp (h x y hx hy ((bits_eq _ _).mpr he))⟩

theorem cone_iff {P Q : Tape → Prop} (he : ∀ x, P x ↔ Q x) :
    OnCone P ↔ FourStatement.OnCone Q :=
  ⟨fun ⟨b,h⟩ => ⟨b,fun x hx => (he x).mp (h x hx)⟩,
    fun ⟨b,h⟩ => ⟨b,fun x hx => (he x).mpr (h x hx)⟩⟩

theorem finite_iff (x z : Tape) : FiniteREA x z ↔ FourStatement.FiniteREA x z := by
  constructor
  · rintro ⟨us,he⟩
    have rep (l : Tower.Stack) :
        ∃ u : ℕ → Tape, u 0 = x ∧
        (∀ i < l.length, ∃ a, CEIn (u i) a ∧ u (i+1) = join (u i) a) ∧
        u l.length = Tower.tip l x := by
      induction l with
      | nil => exact ⟨fun _ => x,rfl,by simp,rfl⟩
      | cons p l ih =>
        obtain ⟨u,hu,hi,ht⟩ := ih
        let v := Function.update u (l.length+1) (Tower.tip (p::l) x)
        refine ⟨v,by simp [v,hu],?_,by simp [v]⟩
        intro i h
        simp only [List.length_cons] at h
        by_cases e : i = l.length
        · subst i
          have hc : CE p.answer :=
            ⟨_,⟨_,p.pr,fun _ _ => Iff.rfl⟩,fun _ _ => (flag_true _).symm⟩
          exact ⟨_,ce_in hc _,by simp [v,ht,Tower.tip]⟩
        · obtain ⟨a,ha,heq⟩ := hi i (by omega)
          have e' : i ≠ l.length+1 := by omega
          exact ⟨a,by simpa [v,e'] using ha,by simpa [v,e,e'] using heq⟩
    obtain ⟨u,hu,hi,ht⟩ := rep us
    refine ⟨us.length,u,hu,?_,(bits_eq _ _).mpr (he.trans (congrArg degree ht.symm))⟩
    intro i h
    obtain ⟨a,ha,h'⟩ := hi i h
    exact ⟨a,(ce_intrinsic _ _).mp ha,h'⟩
  · rintro ⟨n,u,h₀,hstep,he⟩
    have hu (m : ℕ) (hm : m ≤ n) : Level m x (u m) := by
      induction m with
      | zero => rw [h₀]; exact Level.zero x
      | succ m ih =>
        obtain ⟨a,ha,h'⟩ := hstep m hm
        rw [h']
        exact (ih (by omega)).step ((ce_intrinsic _ _).mpr ha)
    exact ((hu n le_rfl).congr ((bits_eq _ _).mp he)).finite

theorem cone_checked : FourStatement.ConeDichotomy := by
  intro b f hf hi
  rw [← BorelSpace.measurable_eq (α := ℕ → Bool)] at hf
  have hinv : InvariantOn b (augmented f) := invariant_iff.mpr hi
  have h := corollary_11_1 standard hf hinv
  have eq : OnCone (fun x => Avoid standard x (join x (f x))) ↔
      FourStatement.OnCone (fun x => FourStatement.Avoid x (FourStatement.Joined f x)) :=
    cone_iff (fun _ => avoid_intrinsic _ _ _)
  rw [← eq]
  exact h

theorem upper_checked : FourStatement.FiniteUpperBounds := by
  intro b f hf hi hl
  rw [← BorelSpace.measurable_eq (α := ℕ → Bool)] at hf
  have hinv : InvariantOn b (augmented f) := invariant_iff.mpr hi
  obtain ⟨c,hc,h⟩ := corollary_11_2 hf hinv hl
  refine ⟨c,hc,?_⟩
  intro x hx z hz hy a ha
  have hj := h x hx z ((finite_iff x z).mpr hz) hy
  exact ((ce_intrinsic x a).mpr ha).le_jump.trans hj

theorem trichotomy_checked : FourStatement.Trichotomy := by
  intro b f hf hi
  rw [← BorelSpace.measurable_eq (α := ℕ → Bool)] at hf
  have hinv : InvariantOn b f := invariant_iff.mpr hi
  have h := corollary_13_1 standard hf hinv
  have ec : ConstantDegree f ↔
      ∃ y, FourStatement.OnCone (fun x => FourStatement.bits (f x) ≡ᵀ FourStatement.bits y) :=
    exists_congr fun y => cone_iff (fun x => (bits_eq _ _).symm)
  have ei : IdentityDegree f ↔
      FourStatement.OnCone (fun x => FourStatement.bits (f x) ≡ᵀ FourStatement.bits x) :=
    cone_iff (fun _ => (bits_eq _ _).symm)
  have eh : StrictDNC standard f ↔
      FourStatement.OnCone (fun x => FourStatement.bits x ≤ᵀ FourStatement.bits (f x) ∧
        ¬FourStatement.bits (f x) ≤ᵀ FourStatement.bits x ∧ FourStatement.Avoid x (f x)) := by
    apply cone_iff
    intro x
    rw [lt_iff_le_not_ge, and_assoc, avoid_intrinsic]
    rfl
  rw [ec,ei,eh] at h
  exact h

end FourDNC
end
