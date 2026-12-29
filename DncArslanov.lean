import DncStages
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

/-! A settling-time form of relative Arslanov completeness. It suffices
that partial approximations have the right unique value at every late
stage, and that the join can recognize a bound. An arbitrary successful
stage is enough when we compile the diagonal program. -/

variable {Φ : Numbering} {x y : Tape} {d : ℕ → ℕ}

theorem settling_complete (hd : DNC Φ x d)
    {R : (ℕ × ℕ) × ℕ → Tape → Prop} (hr : Search R)
    {T : ℕ × ℕ → Tape → Prop} (ht : Search T)
    (total : ∀ k, ∃ t, T (k,t) (join x y))
    (stable : ∀ k t, T (k,t) (join x y) → ∀ s ≥ t, ∀ m, R ((k,m),s) x ↔ m = d k)
    (J : Listing) : degree (J.answer x) ≤ degree (join x y) := by
  have h := ((query_snapshot J (n := fun a : (ℕ × ℕ × ℕ) × ℕ => a.1.1)
    (by fun_prop) Primrec.snd (Primrec.const true)).search.and
    (hr.pre (f := fun a => (a.1.2,a.2)) (by fun_prop))).ex
  obtain ⟨j,hj,hs,hdm⟩ := Φ.compile h
  have decides (n t : ℕ) (hT : T (j n,t) (join x y)) :
      J.answer x n = snapshot J x t n := by
    by_cases he : snapshot J x t n = true
    · exact ((enter J x n).mpr ⟨t,he⟩).trans he.symm
    suffices hne : ¬ J.answer x n = true from
      (Bool.eq_false_iff.mpr hne).trans (Bool.eq_false_iff.mpr he).symm
    intro hyes
    obtain ⟨s,hjs⟩ := (enter J x n).mp hyes
    have late (r : ℕ) (hjr : snapshot J x r n = true) : t ≤ r := by
      by_contra! hn
      exact he ((flag_true _).mpr (J.rises x n hn.le ((flag_true _).mp hjr)))
    have h₁ := (stable _ _ hT s (late _ hjs) _).mpr rfl
    have ha := hdm n x (j n) (d (j n)) ⟨s,hjs,h₁⟩
    obtain ⟨r,hjr,hm⟩ := hs n x (j n) _ (Part.get_mem ha)
    exact hd (j n) _ (Part.get_mem ha) ((stable _ _ hT r (late r hjr) _).mp hm).symm
  have dec := (ht.pre (f := fun a : Atom × ℕ => (j a.1.1,a.2)) (by fun_prop)).and
    (query_snapshot J (n := fun a => a.1.1) (b := fun a => a.1.2) (by fun_prop)
      Primrec.snd (by fun_prop)).even.search
  apply Oracle.le_iff.mpr
  apply dec.ex.reduces
  intro n b
  simp only [evens_join]
  constructor
  · rintro ⟨t,ht',hb⟩
    exact (decides n t ht').trans hb
  · intro hb
    obtain ⟨t,ht'⟩ := total (j n)
    exact ⟨t,ht',(decides n t ht').symm.trans hb⟩

/-- A c.e. oracle computing a relative DNC function computes every
relative c.e. set. -/
theorem complete_listing (U J : Listing) (h : Avoid Φ x (join x (U.answer x))) :
    degree (J.answer x) ≤ degree (join x (U.answer x)) := by
  obtain ⟨d,hred,hd⟩ := h
  obtain ⟨i,hi⟩ := Φ.at_oracle hred
  have hs := Φ.search (n := @Prod.fst ℕ ℕ) (Primrec.const i) Primrec.fst Primrec.snd
  obtain ⟨u,hu,he,_⟩ := search_stages hs
  let c := fun a : (ℕ × ℕ) × (ℕ × ℕ) => u ((a.1.1,a.2.1),a.2.2)
  have hc : Primrec c := by unfold c; fun_prop
  have hq : Query fun a z => yes (given z) (c a) ∧
      yes (given z) (U.agreeTest (useOf (c a)) a.1.2) :=
    (Query.and ⟨c,hc,fun _ _ => Iff.rfl⟩
      ⟨_,U.agreeTest_pr (useOf_pr.comp hc) (by fun_prop),fun _ _ => Iff.rfl⟩)
  have hR := search_snapshot U (hs.pre (@Primrec.fst (ℕ × ℕ) ℕ _ _)) Primrec.snd
  apply settling_complete hd hR hq.search.ex _ _ J
  · intro k
    have h₁ : d k ∈ Φ.eval i (join x (U.answer x)) k := by rw [hi]; exact Part.mem_some _
    obtain ⟨r,hr⟩ := (he (k,d k) _).mp h₁
    obtain ⟨t,ht⟩ := (settled U x (useOf (u ((k,d k),r)))).exists
    exact ⟨t,(d k,r),hr,(agree_iff _ _ _ _ _).mpr ht⟩
  · rintro k t ⟨⟨m,r⟩,hm,ha⟩ s hst l
    have hag : SameBelow (useOf (u ((k,m),r))) (snapshot U x t) (U.answer x) :=
      (agree_iff _ _ _ _ _).mp ha
    have hm' : m ∈ Φ.eval i (join x (U.answer x)) k := (he (k,m) _).mpr ⟨r,hm⟩
    rw [hi] at hm'
    have eq : m = d k := Part.mem_some_iff.mp hm'
    have hh := (test_local ((remains hst hag).join_left x)).mpr hm
    have hn : m ∈ Φ.eval i (join x (snapshot U x s)) k := (he (k,m) _).mpr ⟨r,hh⟩
    exact ⟨fun hl => (Part.mem_unique hl hn).trans eq,fun hl => (hl.trans eq.symm).symm ▸ hn⟩

/-- Lemma 10.1, relative Arslanov completeness. -/
theorem arslanov (hce : CEIn x y) (h : Avoid Φ x (join x y)) :
    degree (jump x) ≤ degree (join x y) := by
  obtain ⟨U,rfl⟩ := hce.list
  obtain ⟨J,hJ⟩ := jump_ce.list
  rw [← hJ]
  exact complete_listing U J h

theorem pointwise {f : Tape → Tape} (h : Avoid Φ x (augmented f x))
    (hce : CEIn x y) (hy : degree (f x) ≤ degree (join x y)) :
    degree (jump x) ≤ degree (join x y) :=
  arslanov hce (h.up (join_le.mpr ⟨below_join _ _,hy⟩))

end FourDNC
end
