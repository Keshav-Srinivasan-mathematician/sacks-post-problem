import DncCofinal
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


/-! Additional links with the statements of the numbered lemmas.
The translator and the estimator below are each a single ordinary
oracle program. The four symmetries are only required on the cone. -/

open scoped Classical
variable {p : Cube} {B : Tape} {f : Tape → Tape} {Φ : Numbering}

/-- Every clopen of the pair (x, x ⊕ f x) can be tested on the second
component alone, by pulling it back under y ↦ (evens y, y). -/
theorem joint_exhausts {C : Set (Tape × Tape)} (hC : IsClopen C) :
    ∃ u : Test, ∀ f : Tape → Tape, ∀ x,
      x ∈ joint f u ↔ (x, augmented f x) ∈ C := by
  have he : Continuous evens := continuous_pi (fun i => continuous_apply (2*i))
  obtain ⟨u,hu⟩ := test_exists (hC.preimage (he.prodMk continuous_id))
  refine ⟨u, fun f x => ?_⟩
  rw [joint,hu]
  simp only [mem_preimage,augmented,evens_join,id_eq]

/-- The diagonal halting set for the natural-valued numbering. -/
def Numbering.halts (Φ : Numbering) (x : Tape) := domain (fun n => Φ.eval n x n)

theorem Numbering.halts_degree (Φ : Numbering) (x : Tape) :
    degree (Φ.halts x) = degree (jump x) := by
  apply le_antisymm
  · have hg : Program (fun z n => Φ.eval n z n) :=
      graph_program (Φ.search Primrec.fst Primrec.fst Primrec.snd)
    exact domain_complete (hg.run x)
  obtain ⟨P,hP,h⟩ := (ce_iff_program jump).mp jump_ce
  obtain ⟨j,hj,he⟩ := Φ.smn _ (program_pre hP (f := fun n => (Nat.unpair n).1) (by fun_prop))
  have h' : jump x = Φ.halts x ∘ j := by
    funext n
    simp only [Function.comp_apply,halts,domain,he,Nat.unpair_pair,← h]
    cases hh : jump x n <;> simp
  rw [h']
  exact Oracle.le_iff.mpr (reducible.reindex _ hj)

theorem translate_on_cone (hc : ∀ᵐ x ∂law p, degree B ≤ degree x)
    (hf : Measurable f) (hi : Symmetry B f) :
    Nonempty (Translator p f) := by
  obtain ⟨g,hg,hg',he⟩ := extend_cone hf hi
  obtain ⟨D⟩ := translate p hg hg'
  refine ⟨D.K ∩ coneSet B,D.meas.inter (meas_cone B),?_,D.L,D.codes,D.pr,D.code_ok,?_⟩
  · have h : ((D.K ∩ coneSet B)ᶜ : Set Tape) =ᵐ[law p] (D.Kᶜ : Set Tape) := by
      filter_upwards [hc] with x hx
      apply propext
      change x ∈ (D.K ∩ coneSet B)ᶜ ↔ x ∈ D.Kᶜ
      simp [coneSet,hx]
    exact (measureReal_congr h).le.trans D.bound
  · rintro i x ⟨hx,hx'⟩ ⟨hy,hy'⟩
    have h := D.works i x hx hy
    unfold augmented at *
    rwa [he x hx',he _ hy'] at h

/-- One program, with input ⟨row, bit⟩. It is required to work only
when both endpoints are in the common good set. -/
theorem lemma_4_1 (Φ : Numbering) (hc : ∀ᵐ x ∂law p, degree B ≤ degree x)
    (hf : Measurable f) (hi : Symmetry B f) :
    ∃ (K : Set Tape) (l : ℕ), MeasurableSet K ∧
      (law p).real Kᶜ ≤ (8/3)*(1/2:ℝ)^20 ∧
      ∀ i x, x ∈ K → moveRow i x ∈ K → ∀ n,
        Φ.eval l (augmented f x) (Nat.pair i n) =
          Part.some ((augmented f (moveRow i x)) n).toNat := by
  obtain ⟨D⟩ := translate_on_cone hc hf hi
  let P := fun a : (ℕ × ℕ) × Bool => fun z : Tape =>
    yes (D.L (Nat.unpair a.1.1).1 (given z)) (lit ((Nat.unpair a.1.1).2,a.2)) ∧
      a.2.toNat = a.1.2
  have hbool : Primrec Bool.toNat := Primrec.dom_bool _
  have hP : Search P := (D.observe (by fun_prop) (by fun_prop)).and
    (Query.pure (by fun_prop)).search
  obtain ⟨g,hg,hs,hd⟩ := search_program hP.ex
  obtain ⟨l,rfl⟩ := Φ.covers hg
  refine ⟨D.K,l,D.meas,D.bound.trans (by norm_num [η]),?_⟩
  intro i x hx hy n
  have eq (m : ℕ) : (∃ b, P ((Nat.pair i n,m),b) (augmented f x)) ↔
      (augmented f (moveRow i x) n).toNat = m := by
    simp [P,Nat.unpair_pair,D.works i x hx hy,given]
  have ht := hd (augmented f x) _ _ ((eq _).mpr rfl)
  exact Part.eq_some_iff.mpr (by
    have h := (eq _).mp (hs _ _ _ (Part.get_mem ht))
    rw [h]
    exact Part.get_mem ht)

/-- One index estimates every coordinate, simultaneously on G. -/
theorem lemma_6_1 (Φ : Numbering) (hc : ∀ᵐ x ∂law p, degree B ≤ degree x)
    (hf : Measurable f) (hi : Symmetry B f) :
    ∃ (G : Set Tape) (i : ℕ), MeasurableSet G ∧ 99/100 < (law p).real G ∧
      ∀ x ∈ G, ∀ j, ∃ b, b ∈ Φ.eval i (augmented f x) j ∧
        b ≤ 1000 ∧ Near 1 b (rounded p f j) := by
  obtain ⟨D⟩ := translate_on_cone hc hf hi
  obtain ⟨G,g,hm,hb,hg,h⟩ := joint_estimation D hf
  obtain ⟨i,rfl⟩ := Φ.covers hg
  exact ⟨G,i,hm,hb,h⟩

theorem lemma_6_2_on_cone {H : Tape} (hc : ∀ᵐ x ∂law p, degree B ≤ degree x)
    (hf : Measurable f) (hi : Symmetry B f) (h : Estimates p f H) :
    0 < (law p).real {x | degree (augmented f x) ≤ degree (join H x)} := by
  obtain ⟨D⟩ := translate_on_cone hc hf hi
  exact D.reconstruction hf h.canTest

theorem lemma_7_1_on_cone (hp : Majorant Φ B p) (hf : Measurable f)
    (hi : Symmetry B f) (hl : ∀ᵐ x ∂law p, x ∉ low f) :
    ∃ H, ComputesName p H ∧ ¬ Estimates p f H := by
  obtain ⟨D⟩ := translate_on_cone hp.on_cone hf hi
  obtain ⟨H,L,hL,hn⟩ := hard_name hp D hf hl
  exact ⟨H,hL.computes,fun h => hn h.canTest⟩

theorem lemma_8_1 (hp : Majorant Φ B p) (hf : Measurable f)
    (hi : Symmetry B f) (hl : ∀ᵐ x ∂law p, x ∉ low f) :
    ∀ e, ∃ n, Light p e n 3 (prefixOf (rounded p f) (n+1)) := by
  obtain ⟨D⟩ := translate_on_cone hp.on_cone hf hi
  exact light_prefixes hp D hf hl

/-- The c.e. operator given by the domain of a natural-valued program. -/
def Numbering.enumerated (Φ : Numbering) (i : ℕ) (x : Tape) := domain (Φ.eval i x)

theorem Numbering.c_e (Φ : Numbering) (i : ℕ) : Enumerates (Φ.enumerated i) :=
  ⟨Φ.eval i, Φ.runs i, fun _ _ => flag_true _⟩

theorem Numbering.lists (Φ : Numbering) (V : Tape → Tape) :
    Enumerates V ↔ ∃ i, Φ.enumerated i = V := by
  constructor
  · rintro ⟨P,hP,h⟩
    obtain ⟨i,rfl⟩ := Φ.covers hP
    refine ⟨i,?_⟩
    funext x n
    rw [enumerated,domain,← h]
    cases he : V x n <;> simp
  · rintro ⟨i,rfl⟩
    exact Φ.c_e i

/-- The same law even works simultaneously for every acceptable
numbering. The diagonal, the enumeration of operators and the jump
in this statement are all taken from the displayed Φ. -/
theorem both_dichotomies (B : Tape) :
    ∃ p : Cube, (∀ᵐ x ∂law p, degree B ≤ degree x) ∧ ∀ Φ : Numbering,
      (∀ f : Tape → Tape, Measurable f → Symmetry B f →
        Xor' (∀ᵐ x ∂law p, degree (f x) ≤ degree x)
             (∀ᵐ x ∂law p, ∃ d : ℕ → ℕ, natOracle d ≤ᵀ oracle (join x (f x)) ∧
                ∀ e m, m ∈ Φ.eval e x e → d e ≠ m)) ∧
      (∀ i, Symmetry B (Φ.enumerated i) →
        Xor' (∀ᵐ x ∂law p, degree (Φ.enumerated i x) ≤ degree x)
             (∀ᵐ x ∂law p, degree (Φ.halts x) ≤ degree (join x (Φ.enumerated i x)))) := by
  obtain ⟨p,hp⟩ := fixed_parameter standard B
  refine ⟨p,hp.on_cone,fun Φ => ⟨?_,?_⟩⟩
  · intro f hf hi
    change Xor' _ (∀ᵐ x ∂law p, Avoid Φ x (join x (f x)))
    simpa only [avoid_intrinsic] using hp.dichotomy hf hi
  · intro i hi
    simpa only [Numbering.halts_degree] using hp.ce_dichotomy (Φ.c_e i).ce hi

end FourDNC
end
