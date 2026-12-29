import DncTheoremB
import FourStatement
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

/-! Bridge to the independent formulation. -/

open Effective.Coordinates (address)
variable {Φ : Numbering} {x y : Tape}

/-- Reindexing the cylindrical product gives the ordinary product
measure directly on binary sequences. -/
theorem law_product (p : Cube) :
    law p = FourStatement.product (fun n => Grid.bias p (address.key n)) := by
  have eq : address.tape = (MeasurableEquiv.piCongrLeft (fun _ => Bool) address.key.symm :
      Grid.X → Tape) := by
    funext a i
    have h := MeasurableEquiv.piCongrLeft_apply_apply address.key.symm
      (β := fun _ => Bool) a (address.key i)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  unfold law
  rw [eq]
  have h := Measure.infinitePi_map_piCongrLeft
    (fun i => Bits.coin (Grid.bias p (address.key i))) address.key.symm
  simp only [Equiv.apply_symm_apply] at h
  exact h

theorem avoid_intrinsic (Φ : Numbering) (x y : Tape) :
    Avoid Φ x y ↔ FourStatement.Avoid x y := by
  constructor
  · rintro ⟨d,hd,hdnc⟩ q hq
    obtain ⟨P,hP,hP'⟩ := lift_reduction (x := x) hq
    obtain ⟨j,hj,h⟩ := Φ.smn _ (program_pre hP (f := fun n => (Nat.unpair n).1) (by fun_prop))
    obtain ⟨Q,hQ,hQ'⟩ := lift_reduction hd
    have he : natOracle (d ∘ j) = (fun a => Q y (j a)) := by rw [hQ']; rfl
    refine ⟨d ∘ j,show natOracle (d ∘ j) ≤ᵀ oracle y from
      he.symm ▸ (program_pre hQ hj).run y,?_⟩
    intro n m hm
    apply hdnc (j n) m
    simpa only [h,Nat.unpair_pair,hP'] using hm
  · intro h
    have hg : Program (fun z n => Φ.eval n z n) :=
      graph_program (Φ.search Primrec.fst Primrec.fst Primrec.snd)
    exact h _ (hg.run x)

theorem ce_intrinsic (x a : Tape) : CEIn x a ↔ FourStatement.CEIn x a := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q,hq,fun _ => flag_true _⟩
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    funext n
    rw [domain,← h n]
    cases a n <;> simp

theorem bits_eq (x y : Tape) :
    FourStatement.bits x ≡ᵀ FourStatement.bits y ↔ degree x = degree y := by
  rw [le_antisymm_iff]
  rfl

theorem four_checked : FourStatement.FourPermutations := by
  refine ⟨gen,gen_pr,fun B => ?_⟩
  obtain ⟨p,hp⟩ := fixed_parameter standard B
  refine ⟨fun n => Grid.bias p (address.key n),?_⟩
  rw [← law_product p]
  refine ⟨inferInstance,hp.on_cone,fun f hf hi => ?_⟩
  rw [← BorelSpace.measurable_eq (α := ℕ → Bool)] at hf
  have h₁ : Symmetry B f := fun x hx b z => (bits_eq _ _).mp (hi x hx b z)
  apply exclusive
  · rcases alternatives hp hf h₁ with h | h
    · exact Or.inl h
    right
    filter_upwards [h] with x hx
    refine ⟨(avoid_intrinsic _ _ _).mp hx,fun a ha hfa w hw => ?_⟩
    have ht := pointwise (f := f) hx ((ce_intrinsic x a).mpr ha) hfa
    exact ((ce_intrinsic _ _).mpr hw).le_jump.trans ht
  · intro h₀ h₁
    obtain ⟨x,hx,hy⟩ := (h₀.and h₁).exists
    exact disjoint_events standard f x hx ((avoid_intrinsic _ _ _).mpr hy.1)

/-- The c.e. degree conclusion also allows Borel, pointwise choices of
relative indices, with the index allowed to vary arbitrarily with x. -/
theorem sacks_checked : FourStatement.Sacks := by
  rintro ⟨B,f,hf,hi,hm⟩
  rw [← BorelSpace.measurable_eq (α := ℕ → Bool)] at hf
  have hI : InvariantOn B f := fun x y hx hy e =>
    (bits_eq _ _).mp (hi x y hx hy ((bits_eq _ _).mpr e))
  obtain ⟨p,hp⟩ := fixed_parameter standard B
  rcases alternatives hp hf hI.aug.four with h | h
  · obtain ⟨x,hx,h₀⟩ := (hp.on_cone.and h).exists
    exact (hm x hx).2.2.1 h₀
  · obtain ⟨x,hx,h₁⟩ := (hp.on_cone.and h).exists
    obtain ⟨ha,hx',_,w,hw,hn⟩ := hm x hx
    have hj := arslanov ((ce_intrinsic _ _).mpr ha) h₁
    exact hn (((ce_intrinsic _ _).mpr hw).le_jump.trans
      (hj.trans (join_le.mpr ⟨hx',le_rfl⟩)))

end FourDNC
end
