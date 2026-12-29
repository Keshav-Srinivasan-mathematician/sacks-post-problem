import DncTests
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

/-! The two uses of a name. Either the rounded stream can be
estimated using finite advice, or relative diagonal avoidance follows
from the closer estimates. Both searches are c.e. oracle relations
before any successful outputs are selected. -/

def Reports (a : ℕ → ℕ) (r : ℕ) (t : ℕ × ℕ → Tape → Prop) (x : Tape) :=
  (∀ j, ∃ b, t (j,b) x) ∧ ∀ j b, t (j,b) x → b ≤ 1000 ∧ Near r b (a j)

def Reads (a : ℕ → ℕ) (r : ℕ) (x : Tape) :=
  ∃ t, Search t ∧ Reports a r t x

def Sparse (p : Cube) (a : ℕ → ℕ) :=
  ∀ e, ∃ n, Light p e n 3 (prefixOf a (n+1))

theorem read_heavy {p : Cube} {a : ℕ → ℕ} {x : Tape} {L : ℕ}
    (ha : ∀ j, a j ≤ 1000) (h : ¬Sparse p a) (hx : Names p L x) :
    Reads a 6 x := by
  unfold Sparse at h
  push_neg at h
  obtain ⟨e,heavy⟩ := h
  obtain ⟨N,hN⟩ := finite_packing p e a
  let τ := prefixOf a N
  let Q := fun d : (ℕ × ℕ) × ℕ => d.1.2 ≤ 1000 ∧ N ≤ d.2+1 ∧ d.1.1 ≤ d.2
  let G := fun d : ((ℕ × ℕ) × ℕ) × Word =>
    ¬Close N 0 d.2 τ ∨ Near 6 (atD d.2 d.1.1.1) d.1.1.2
  obtain ⟨u,hu,he⟩ := recognizes_light (p := p) (L := L)
    (n := fun d : ((ℕ × ℕ) × ℕ) × Word => d.1.2) (Primrec.const e)
    (by fun_prop) (Primrec.const 3) Primrec.snd
  have hG : Check G := by unfold G; fun_prop
  have hQ : Check Q := by unfold Q; fun_prop
  have hR := search_all (l := fun d : (ℕ × ℕ) × ℕ => vocab (d.2+1))
    (by fun_prop) (search_or (Query.pure hG).search hu)
  refine ⟨_,((Query.pure hQ).search.and hR).ex,?_,?_⟩
  · intro j
    obtain ⟨n,hn,hj,hw⟩ := hN j
    refine ⟨a j,n,⟨ha j,hn,hj⟩,fun w hmem => ?_⟩
    by_cases h₁ : Close N 0 w τ
    · by_cases h₂ : Near 6 (atD w j) (a j)
      · exact .inl (.inr h₂)
      · exact .inr ((he _ x hx).mpr (hw w hmem h₁ h₂))
    · exact .inl (.inl h₁)
  · rintro j b ⟨n,⟨hb,hn,hj⟩,hall⟩
    refine ⟨hb,?_⟩
    have h₀ : Close N 0 (prefixOf a (n+1)) τ := by
      intro i hi
      unfold τ
      rw [at_prefix a (lt_of_lt_of_le hi hn),at_prefix a hi]
      simp [Near]
    rcases hall _ (prefix_mem ha (n+1)) with h₁ | h₂
    · have h₃ : Near 6 (atD (prefixOf a (n+1)) j) b := h₁.resolve_left (not_not.mpr h₀)
      rw [at_prefix a (Nat.lt_succ_of_le hj)] at h₃
      exact h₃.symm
    · exact (heavy n ((he (((j,b),n),prefixOf a (n+1)) x hx).mp h₂)).elim

theorem check_member {A B : Type} [Primcodable A] [Primcodable B] {b : A → B} {l : A → List B}
    (hb : Primrec b) (hl : Primrec l) : Check fun a => b a ∈ l a :=
  (Check.allList (p := fun a v => ¬(v = b a)) hl (by fun_prop)).neg.iff
    (fun _ => by simp)

theorem diagonal_search {Φ : Numbering} {p : Cube} {a : ℕ → ℕ}
    {x y : Tape} {L : ℕ} (hxy : evens y = x) (hx : Names p L x) (he : x ∉ errAll Φ p a)
    (hs : Sparse p a) (hr : Reads a 1 y) : Avoid Φ x y := by
  obtain ⟨t,ht,htot,hsound⟩ := hr
  let G := fun d : (ℕ × ℕ) × (ℕ × Word) =>
    d.2.2 ∈ vocab (d.2.1+1) ∧ encode d.2.2 = d.1.2
  have hg : Check G := by
    unfold G
    apply Check.conj
    · apply check_member <;> fun_prop
    · fun_prop
  obtain ⟨u,hu,h⟩ := recognizes_light (p := p) (L := L)
    (e := fun d : (ℕ × ℕ) × (ℕ × Word) => d.1.1)
    (n := fun d => d.2.1) (w := fun d => d.2.2)
    (by fun_prop) (by fun_prop) (Primrec.const 2) (by fun_prop)
  have hR := search_all (l := fun d : (ℕ × ℕ) × (ℕ × Word) => List.range (d.2.1+1))
    (by fun_prop) (ht.pre (f := fun b => (b.2,atD b.1.2.2 b.2)) (by fun_prop))
  apply avoid_search ((Query.pure hg).search.and ((search_evens hu).and hR)).ex
  · intro e
    obtain ⟨n,hn⟩ := hs e
    choose z hz using htot
    have hm := prefix_mem (fun j => (hsound _ _ (hz j)).1) (n+1)
    have hc : Close (n+1) 1 (prefixOf z (n+1)) (prefixOf a (n+1)) := by
      intro j hj
      rw [at_prefix z hj,at_prefix a hj]
      exact (hsound _ _ (hz j)).2
    refine ⟨encode (prefixOf z (n+1)),(n,prefixOf z (n+1)),⟨hm,rfl⟩,?_,?_⟩
    · exact (h ((e,encode (prefixOf z (n+1))),n,prefixOf z (n+1)) (evens y) (hxy.symm ▸ hx)).mpr (light_mono (r := 2) hc hn)
    · intro j hj
      simpa only [at_prefix z (List.mem_range.mp hj)] using hz j
  · rintro e m ⟨⟨n,w⟩,⟨hm,hm'⟩,hl,hw⟩
    change encode w = m at hm'
    subst m
    refine avoid_codes he hm ?_ ((h ((e,encode w),n,w) (evens y) (hxy.symm ▸ hx)).mp hl)
    intro j hj
    rw [at_prefix a hj]
    exact (hsound j _ (hw j (List.mem_range.mpr hj))).2

end FourDNC
end
