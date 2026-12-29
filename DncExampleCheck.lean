import FourExampleStatement
import DncPageOne
import DncExample
open MeasureTheory Set TopologicalSpace
open Filter hiding join
open SacksChecks SacksChecks.Effective SacksChecks.Effective.Oracle
open scoped Computability Topology Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace FourDNC

/-! Keep the same numbering in all three places in the final example.
A comparison of degrees alone would not suffice for truth tables. -/

namespace Explicit

theorem map_computable {α β : Type} [Primcodable α] [Primcodable β] [Inhabited α]
    {f : α → β} (hf : Computable f) : Computable (List.map f) := by
  let step := fun (l : List α) (p : ℕ × List β) => p.2 ++ [f (l.getD p.1 default)]
  have hs : Computable₂ step :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp ((Primrec.list_getD default).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd)))).to₂
  have h := Computable.nat_rec Computable.list_length (Computable.const []) hs
  apply h.of_eq
  intro l
  have e (n : ℕ) (hn : n ≤ l.length) :
      Nat.rec (motive := fun _ => List β) [] (fun i r => step l (i,r)) n =
      (l.take n).map f := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n < l.length := hn
      simp only [Nat.rec,ih hlt.le]
      simp only [step,List.take_succ_eq_append_getElem hlt,
        List.map_append,List.map_cons,List.map_nil,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt,Option.getD_some]
  simpa only [List.take_length] using e l.length le_rfl

theorem tt_change {x y x' y' : Tape} {a b : ℕ → ℕ}
    (h : TruthTable y x) (ha : Computable a) (hb : Computable b)
    (hy : ∀ n, y' n = y (a n)) (hx : ∀ n, x n = x' (b n)) :
    PageOne.TruthTable y' x' := by
  obtain ⟨t,ht,he⟩ := h
  let g := fun c : Atom => (b c.1,c.2)
  have hg : Computable g := (hb.comp Computable.fst).pair Computable.snd
  refine ⟨fun n => (t (a n)).map (List.map g),
    (map_computable (map_computable hg)).comp (ht.to_comp.comp ha),?_⟩
  intro n
  rw [hy,he]
  constructor
  · rintro ⟨l,hl,hl'⟩
    refine ⟨_,List.mem_map_of_mem hl,?_⟩
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    exact (hx c.1).symm.trans (Option.some.inj (hl' _ hc))
  · rintro ⟨s,hs,hs'⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
    refine ⟨l,hl,fun c hc => ?_⟩
    exact congrArg some ((hx _).trans (hs' (g c) (List.mem_map_of_mem hc)))

variable {Φ : PageOne.ListOfPrograms}

theorem tt_jumps (h : PageOne.Hypotheses Φ) {x z : Tape}
    (ht : TruthTable (jump z) (jump x)) :
    PageOne.TruthTable (PageOne.jump Φ z) (PageOne.jump Φ x) := by
  obtain ⟨i,hi⟩ := domain_index (diag h z)
  obtain ⟨a,ha,he⟩ := (ce_index i).complete
  obtain ⟨q,hq,eq⟩ := ce_in jump_ce x
  obtain ⟨b,hb,hb'⟩ := specialize_at h hq
  refine tt_change ht ha.to_comp hb (fun n => ?_) (fun n => ?_)
  · rw [← he,hi]; rfl
  · rw [eq,PageOne.jump,hb']; rfl

def banned (i : ℕ) (z : Tape) :=
  ∃ e, (odds z e).toNat ∈ standard.eval i (evens z) e

theorem search_banned (i : ℕ) : Search (fun _ : ℕ => banned i) := by
  have h : Primrec Bool.toNat := Primrec.dom_bool _
  have he := search_evens (standard.search (e := fun _ : ℕ × Atom => i)
    (n := fun d => d.2.1) (m := fun d => d.2.2.toNat)
    (by fun_prop) (by fun_prop) (h.comp (by fun_prop)))
  have ht := Tab.read (i := fun d : ℕ × Atom => 2*d.2.1+1) (by fun_prop)
  have hb := (ht.pair (Tab.pure (f := fun d => d.2.2) (by fun_prop))).query
    (r := fun a => a.1 = a.2) (by fun_prop)
  apply (hb.search.and he).ex.iff
  intro n z
  constructor
  · rintro ⟨⟨e,b⟩,heq,hm⟩
    change odds z e = b at heq
    exact ⟨e,by rw [heq]; exact hm⟩
  · rintro ⟨e,he'⟩
    exact ⟨(e,odds z e),rfl,he'⟩

theorem low (h : PageOne.Hypotheses Φ) (x : Tape) :
    ∃ d, (∀ e m, m ∈ Φ e x e → (d e : Bool).toNat ≠ m) ∧
      TruthTable (jump (join x d)) (jump x) := by
  obtain ⟨i,hi⟩ := standard.at_oracle (diag h x)
  have hne : ∃ d, ¬banned i (join x d) := by
    let d := fun e => flag (0 ∈ Φ e x e)
    refine ⟨d,?_⟩
    simp only [banned,odds_join,evens_join,hi]
    rintro ⟨e,he⟩
    by_cases hh : 0 ∈ Φ e x e
    · rw [(show d e = true from (flag_true _).mpr hh)] at he
      exact Nat.zero_ne_one (Part.mem_unique hh he)
    · rw [(show d e = false from (flag_false _).mpr hh)] at he
      exact hh he
  obtain ⟨d,hd,ht⟩ := Basis.choose_low (search_banned i) hne
  simp only [banned,odds_join,evens_join,hi] at hd
  exact ⟨d,fun e m hm he => hd ⟨e,by rw [he];exact hm⟩,ht⟩

end Explicit

theorem example_checked : PageOne.LowExample := by
  intro Φ h x
  obtain ⟨d,hd,ht⟩ := Explicit.low h x
  have ha : PageOne.DNC Φ x (join x d) :=
    ⟨_,show oracle d ≤ᵀ oracle (join x d) from second_le _ _,hd⟩
  have hl : degree x < degree (join x d) := lt_of_le_not_ge (below_join _ _)
    (fun hx => no_self standard x (((Explicit.dnc_iff h x _).mp ha).up hx))
  have hu : degree (join x d) < degree (PageOne.jump Φ x) := by
    rw [Explicit.jump_degree h]
    exact lt_of_lt_of_le (Oracle.strict _) ht.le
  exact ⟨d,hd,Explicit.tt_jumps h ht,⟨hl.le,hl.not_ge⟩,⟨hu.le,hu.not_ge⟩,ha⟩

end FourDNC
end
