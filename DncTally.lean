import DncRecovery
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
open scoped Classical

/-! An effective lower bound on the fraction of responses to a
partial positive test. We count against the size of the whole list. -/

theorem tally_search {A : Type} [Primcodable A] {m b : A → ℕ}
    {P : A × ℕ → Tape → Prop} (hm : Primrec m) (hd : ∀ a, 0 < m a)
    (hb : Primrec b) (hp : Search P) :
    Search fun a x => (b a:ℝ) < 1000 * ((voters m P a x).card / (m a:ℝ)) + 4/5 := by
  obtain ⟨u,hu,h,mono⟩ := search_stages hp
  let c := fun d : (A × ℕ) × ℕ => u ((d.1.1,d.2),d.1.2)
  let Q := fun d x => yes (given x) (c d)
  let N := fun d : A × ℕ => m d.1
  have hN : Primrec N := hm.comp Primrec.fst
  have hq : Query Q := ⟨c,by unfold c; fun_prop,fun _ _ => Iff.rfl⟩
  have hr := qmul (QVal.ofNat (Primrec.const 1000))
    ((hq.count hN).div hN (fun d => hd d.1))
  have ht := (QVal.ofNat (hb.comp (@Primrec.fst A ℕ _ _))).lt
    (qadd hr (QVal.rational 4 5 (by decide)))
  apply ht.search.ex.iff
  intro a x
  simp only [Nat.cast_ofNat]
  constructor
  · rintro ⟨s,hs⟩
    have sub : voters N Q (a,s) x ⊆ voters m P a x := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h _ x).mpr
        ⟨s,(Finset.mem_filter.mp hi).2⟩⟩
    have le : ((voters N Q (a,s) x).card:ℝ) ≤ (voters m P a x).card :=
      Nat.cast_le.mpr (Finset.card_le_card sub)
    apply hs.trans_le
    dsimp only [N]
    gcongr
  · intro hs
    have he : ∀ i ∈ (voters m P a x).toList, ∃ r, yes (given x) (u ((a,i.val),r)) :=
      fun i hi => (h _ x).mp (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    obtain ⟨s,hs'⟩ := bound_list he
    have sub : voters m P a x ⊆ voters N Q (a,s) x := by
      intro i hi
      obtain ⟨r,hr,h₁⟩ := hs' i (Finset.mem_toList.mpr hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mono _ x r s hr h₁⟩
    have le : ((voters m P a x).card:ℝ) ≤ (voters N Q (a,s) x).card :=
      Nat.cast_le.mpr (Finset.card_le_card sub)
    refine ⟨s,hs.trans_le ?_⟩
    dsimp only [N]
    gcongr

/-! Tests on the join also test all clopens in the joint law, since
the even track recovers the input. -/

def joint (f : Tape → Tape) (u : Test) := augmented f ⁻¹' event u
def rho (p : Cube) (f : Tape → Tape) (u : Test) := (law p).real (joint f u)

variable {p : Cube} {f : Tape → Tape}

theorem meas_joint (hf : Measurable f) (u : Test) : MeasurableSet (joint f u) :=
  (event_clopen u).2.measurableSet.preimage (measurable_aug hf)

theorem rho_neg (p : Cube) (hf : Measurable f) (u : Test) :
    rho p f (negative u) = 1 - rho p f u := by
  have h : joint f (negative u) = (joint f u)ᶜ := by
    ext x; simp [joint,event]
  unfold rho
  rw [h,measureReal_compl (meas_joint hf u),measureReal_univ_eq_one]

def rounded (p : Cube) (f : Tape → Tape) (j : ℕ) :=
  ⌈1000 * rho p f (parse Test j) - 1/2⌉₊

theorem round_spec (p : Cube) (f : Tape → Tape) (j : ℕ) :
    rounded p f j ≤ 1000 ∧ |(rounded p f j:ℝ) - 1000 * rho p f (parse Test j)| ≤ 1/2 := by
  let t := rho p f (parse Test j)
  have h : 0 ≤ t ∧ t ≤ 1 := mass_unit (law p) _
  change ⌈1000*t-1/2⌉₊ ≤ 1000 ∧ |(⌈1000*t-1/2⌉₊:ℝ) - 1000*t| ≤ 1/2
  constructor
  · apply Nat.ceil_le.mpr; push_cast; linarith
  · apply abs_le.mpr
    constructor
    · linarith [Nat.le_ceil (1000*t-1/2)]
    · by_cases he : 1000*t-1/2 ≤ 0
      · rw [Nat.ceil_eq_zero.mpr he]; push_cast; linarith
      · linarith [Nat.ceil_lt_add_one (le_of_not_ge he)]

def observed (D : Translator p f) (j : ℕ) (u : Test) (y : Tape) : ℝ :=
  ((Finset.univ.filter fun i : Fin (width j) => yes (D.L i.val (given y)) u).card:ℝ) /
    width j

theorem observed_search (D : Translator p f) {A : Type} [Primcodable A]
    {j b : A → ℕ} {u : A → Test} (hj : Primrec j) (hb : Primrec b) (hu : Primrec u) :
    Search fun a y => (b a:ℝ) < 1000 * observed D (j a) (u a) y + 4/5 := by
  have h := tally_search (m := fun a => width (j a)) (width_pr.comp hj)
    (fun a => width_pos (j a)) hb (D.observe Primrec.snd (hu.comp Primrec.fst))
  dsimp only [voters] at h
  unfold observed
  exact h

def passes (D : Translator p f) (d : ℕ × ℕ) (y : Tape) :=
  d.2 ≤ 1000 ∧
  (d.2:ℝ) < 1000 * observed D d.1 (parse Test d.1) y + 4/5 ∧
  ((1000-d.2 : ℕ):ℝ) < 1000 * observed D d.1 (negative (parse Test d.1)) y + 4/5

theorem passes_search (D : Translator p f) : Search (passes D) := by
  unfold passes
  exact (Query.pure (by fun_prop)).search.and
    ((observed_search D (by fun_prop) (by fun_prop) (by fun_prop)).and
      (observed_search D (by fun_prop) (by fun_prop) (by fun_prop)))

end FourDNC
end
