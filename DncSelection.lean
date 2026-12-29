import DncTable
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

/-! Each round selects one pair (time bound, table), using only the
estimation oracle. We can require a high score for *each* member of
the finite list. The only statistic required is a c.e. predicate
distinguishing probabilities above .99 from those at most .97. -/

variable {p : Cube} {f : Tape → Tape} {H : Tape}

def CanTest (p : Cube) (f : Tape → Tape) (H : Tape) :=
  ∃ t : Test → Tape → Prop, Search t ∧
    (∀ u, 99/100 < rho p f u → t u H) ∧
    (∀ u, t u H → 97/100 < rho p f u)

theorem coarse_test (h : Reads (rounded p f) 6 H) : CanTest p f H := by
  obtain ⟨u,hu,ht,hb⟩ := h
  have err (v : Test) (b : ℕ) (h : u (encode v,b) H) :
      |(b:ℝ) - 1000*rho p f v| ≤ 10 := by
    obtain ⟨h₁,h₂⟩ := (hb _ _ h).2
    have h₃ : (b:ℝ) ≤ rounded p f (encode v) + (6:ℝ) := by exact_mod_cast h₁
    have h₄ : (rounded p f (encode v):ℝ) ≤ b + (6:ℝ) := by exact_mod_cast h₂
    have h₅ := (round_spec p f (encode v)).2
    rw [parse_enc] at h₅
    rw [abs_le] at h₅ ⊢
    constructor <;> linarith
  have s := (hu.pre (f := fun d : Test × ℕ => (encode d.1,d.2)) (by fun_prop)).and
    (Query.pure (r := fun d => 980 < d.2) (by fun_prop)).search
  refine ⟨_,s.ex,?_,?_⟩
  · intro v hv
    obtain ⟨b,h⟩ := ht (encode v)
    have he : (980:ℝ) < b := by linarith [(abs_le.mp (err v b h)).1]
    exact ⟨b,h,by exact_mod_cast he⟩
  · rintro v ⟨b,h,hw⟩
    have h' : (980:ℝ) < b := by exact_mod_cast (show 980 < b from hw)
    linarith [(abs_le.mp (err v b h)).2]

abbrev Plan := ℕ × Forecast

namespace Translator
variable (D : Translator p f)

def exam (n i : ℕ) (z : Plan) : Test :=
  both (checkTable z.1 z.2) (done D.codes i (n+1) z.1)

@[fun_prop] theorem exam_pr {A : Type} [Primcodable A] {n i : A → ℕ} {z : A → Plan}
    (hn : Primrec n) (hi : Primrec i) (hz : Primrec z) :
    Primrec fun a => D.exam (n a) (i a) (z a) := by
  have := D.pr
  unfold exam
  fun_prop

theorem pass_iff {x : Tape} {n i : ℕ} {z : Plan} :
    x ∈ joint f (D.exam n i z) ↔
      x ∈ joint f (checkTable z.1 z.2) ∧
      yes (given (augmented f x)) (done D.codes i (n+1) z.1) := yes_both

theorem finishes (n i : ℕ) :
    ∀ᶠ m in atTop, 995/1000 < rho p f (done D.codes i (n+1) m) := by
  let E := fun m => joint f (done D.codes i (n+1) m)
  have hm : Monotone E := fun _ _ h _ hx => done_mono h hx
  let F := D.Kᶜ ∪ moveRow i ⁻¹' D.Kᶜ
  have sub : Fᶜ ⊆ ⋃ m, E m := by
    intro x hx
    have h : x ∈ D.K ∧ moveRow i x ∈ D.K := by
      simpa [F] using hx
    exact mem_iUnion.mpr (D.done_eventually (n+1) i h.1 h.2).exists
  have mf : MeasurableSet F :=
    D.meas.compl.union (D.meas.compl.preimage (row_mp p i).measurable)
  have hf : (law p).real F < 1/1000 := by
    apply (measureReal_union_le _ _).trans_lt
    rw [(row_mp p i).measureReal_preimage D.meas.compl.nullMeasurableSet]
    linarith [D.small]
  have h : 995/1000 < (law p).real (⋃ m, E m) := by
    apply lt_of_lt_of_le _ (measureReal_mono sub)
    rw [measureReal_compl mf,measureReal_univ_eq_one]
    linarith
  exact (increasing_limit (μ := law p) hm).eventually (lt_mem_nhds h)

theorem excellent (hf : Measurable f) (n : ℕ) :
    ∃ z, ∀ i < width n, 99/100 < rho p f (D.exam n i z) := by
  have h := eventually_all.mpr (fun i : Fin (width n) => D.finishes n i.val)
  obtain ⟨m,hm⟩ := h.exists
  obtain ⟨V,hV⟩ := good_prediction p hf m
  refine ⟨(m,V),fun i hi => ?_⟩
  have sub : joint f (done D.codes i (n+1) m) ⊆
      joint f (D.exam n i (m,V)) ∪ (joint f (checkTable m V))ᶜ := by
    intro x hx
    by_cases he : x ∈ joint f (checkTable m V)
    · exact Or.inl (D.pass_iff.mpr ⟨he,hx⟩)
    · exact Or.inr he
  have h₁ := (measureReal_mono (μ := law p) sub).trans (measureReal_union_le _ _)
  have h₂ : 995/1000 < (law p).real (joint f (done D.codes i (n+1) m)) := hm ⟨i,hi⟩
  unfold rho
  linarith

def Reliable (Z : ℕ → Plan) := ∀ n i, i < width n → 97/100 < rho p f (D.exam n i (Z n))

theorem select_plan (hf : Measurable f) (h : CanTest p f H) :
    ∃ (v : ℕ × Plan → Tape → Prop) (Z : ℕ → Plan), Search v ∧
      (∀ n z, v (n,z) H ↔ z = Z n) ∧ D.Reliable Z := by
  obtain ⟨u,hu,h₁,h₂⟩ := h
  have hs := search_all (l := fun d : ℕ × Plan => List.range (width d.1)) (by fun_prop)
    (hu.pre (f := fun d => D.exam d.1.1 d.2 d.1.2) (by fun_prop))
  obtain ⟨v,hv,sub,tot,uniq⟩ := choose_search hs
  have ht : ∀ n, ∃ z, v (n,z) H := by
    intro n
    obtain ⟨z,hz⟩ := D.excellent hf n
    exact tot _ _ ⟨z,fun i hi => h₁ _ (hz i (List.mem_range.mp hi))⟩
  choose Z hZ using ht
  refine ⟨v,Z,hv,fun n z => ⟨fun h => uniq n _ _ H h (hZ n),by rintro rfl; exact hZ n⟩,?_⟩
  exact fun n i hi => h₂ _ (sub n _ _ (hZ n) i (List.mem_range.mpr hi))

end Translator

end FourDNC
end
