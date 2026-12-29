import DncProject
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

/-! A way to force a late entry. For any c.e. test that covers the
complement of the jump, incompleteness forces a false positive. This
is applied one level at a time, keeping the same finite certificate
for the entire chain. -/

namespace Tower

variable {us : Stack} {J : Listing} {z x : Tape}

theorem false_positive (h : ¬ degree (J.answer (base us z)) ≤ degree z)
    {P : ℕ → Tape → Prop} (hp : Search P)
    (hc : ∀ b, J.answer (base us z) b = false → P b z) :
    ∃ b, P b z ∧ J.answer (base us z) b = true := by
  by_contra hn
  have hpos := (query_base us (query_snapshot J (n := @Prod.fst ℕ ℕ)
    Primrec.fst Primrec.snd (Primrec.const true))).search.ex
  have test := search_or ((Query.pure (r := fun a : Atom => a.2 = false)
    (by fun_prop)).search.and (hp.pre Primrec.fst))
    ((Query.pure (r := fun a => a.2 = true) (by fun_prop)).search.and
      (hpos.pre Primrec.fst))
  apply h
  apply Oracle.le_iff.mpr
  apply test.reduces
  intro b v
  change (v = false ∧ P b z ∨ v = true ∧
    ∃ t, snapshot J (base us z) t b = true) ↔ _
  rw [← enter]
  cases v with
  | false =>
    simp only [true_and,Bool.false_eq_true,false_and,or_false]
    exact ⟨fun hh => Bool.eq_false_iff.mpr (fun ht => hn ⟨b,hh,ht⟩),hc b⟩
  | true => simp

abbrev Facts := Word × (ℕ × ℕ) → Test

/-- A total family of certificates in the actual top oracle has a
certificate accompanied by k separated checks, with any prescribed
suffix for its list of markers. -/
theorem force_route (J : Listing) (us : Stack) (x : Tape)
    (h : ¬ degree (J.answer x) ≤ degree (tip us x))
    {g : Facts} (hg : Primrec g) (hall : ∀ l, ∃ v, yes (given (tip us x)) (g (l,v)))
    (k : ℕ) (w : Word) :
    ∃ l v t, skip k l = w ∧ yes (given (tip us x)) (g (l,v)) ∧
      Route us J k l (useOf (g (l,v))) t (tip us x) := by
  induction k generalizing w with
  | zero =>
    obtain ⟨v,hv⟩ := hall w
    obtain ⟨t,h₁,h₂⟩ := ((eventually_ge_atTop (useOf (g (w,v)))).and
      (valid_lim us x _)).exists
    exact ⟨w,v,t,rfl,hv,h₁,h₂⟩
  | succ k ih =>
    let l := fun a : ℕ × (Word × (ℕ × ℕ) × ℕ) => a.2.1
    let v := fun a : ℕ × (Word × (ℕ × ℕ) × ℕ) => a.2.2.1
    let t := fun a : ℕ × (Word × (ℕ × ℕ) × ℕ) => a.2.2.2
    have hl : Primrec l := by unfold l; fun_prop
    have hv : Primrec v := by unfold v; fun_prop
    have ht : Primrec t := by unfold t; fun_prop
    have htest : Primrec fun a => g (l a,v a) := hg.comp (hl.pair hv)
    have hq : Query fun a y => yes (given y) (g (l a,v a)) :=
      ⟨_,htest,fun _ _ => Iff.rfl⟩
    have req := (Query.pure (Check.eq ((skip_pr k).comp hl)
      (g := fun a => a.1::w) (by fun_prop))).and hq
    have chain := route_search us J k hl (useOf_pr.comp htest) ht
    have check := query_base us (query_snapshot J Primrec.fst ht (Primrec.const false))
    let P := fun b y => ∃ d : Word × (ℕ × ℕ) × ℕ,
      (skip k d.1 = b::w ∧ yes (given y) (g (d.1,d.2.1))) ∧
      Route us J k d.1 (useOf (g (d.1,d.2.1))) d.2.2 y ∧
      snapshot J (base us y) d.2.2 b = false
    have hp : Search P := (req.search.and (chain.and check.search)).ex
    have hh : ¬ degree (J.answer (base us (tip us x))) ≤ degree (tip us x) := by
      rwa [base_tip]
    have cover : ∀ b, J.answer (base us (tip us x)) b = false → P b (tip us x) := by
      intro b hb
      obtain ⟨a,m,s,ha,hm,hs⟩ := ih (b::w)
      exact ⟨(a,m,s),⟨ha,hm⟩,hs,Bool.eq_false_iff.mpr fun e =>
        Bool.false_ne_true (hb.symm.trans ((enter _ _ _).mpr ⟨s,e⟩))⟩
    obtain ⟨b,⟨⟨a,m,s⟩,⟨ha,hm⟩,hs,hn⟩,hyes⟩ := false_positive hh hp cover
    obtain ⟨r,hr⟩ := (enter _ _ _).mp hyes
    obtain ⟨q,hq',hq''⟩ := ((eventually_ge_atTop r).and (valid_lim us x r)).exists
    change skip k a = b::w at ha
    have he : atD (skip k a) 0 = b := by rw [ha]; rfl
    change Route us J k a (useOf (g (a,m))) s (tip us x) at hs
    exact ⟨a,m,q,by rw [skip_succ,ha]; rfl,hm,
      hs.extend (by rwa [he]) (by rwa [he]) hq' hq''⟩

end Tower

end FourDNC
end
