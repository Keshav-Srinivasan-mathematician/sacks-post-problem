import DncFoundation
open MeasureTheory Set Filter TopologicalSpace
open SacksChecks SacksChecks.Effective SacksChecks.Effective.Oracle
open Encodable
open scoped Computability Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace FourDNC

/-! Oracle programs with arbitrary natural number outputs. -/

/-- An acceptable numbering, with a universal program and effective
specialization. Program is the uniform version of mathlib's RecursiveIn. -/
structure Numbering where
  eval : ℕ → Family
  universal : Program (fun x n => eval (Nat.unpair n).1 x (Nat.unpair n).2)
  smn : ∀ P : Family, Program P → ∃ j : ℕ → ℕ, Primrec j ∧
    ∀ a x n, eval (j a) x n = P x (Nat.pair a n)

def natOracle (d : ℕ → ℕ) : PF := fun i => Part.some (d i)

def DNC (Φ : Numbering) (x : Tape) (d : ℕ → ℕ) :=
  ∀ e m, m ∈ Φ.eval e x e → d e ≠ m

def Avoid (Φ : Numbering) (x y : Tape) : Prop :=
  ∃ d : ℕ → ℕ, natOracle d ≤ᵀ oracle y ∧ DNC Φ x d

section Choosing
open Nat.Partrec

/-- Turn a search with possibly many successful answers into a deterministic
partial program. The index of the first successful test records its answer. -/
def choiceTest (u : (ℕ × ℕ) × ℕ → Test) (p : ℕ × ℕ) : Test :=
  u ((p.1,(Nat.unpair p.2).1),(Nat.unpair p.2).2)

def firstAnswer (u : (ℕ × ℕ) × ℕ → Test) : Family :=
  fun x => composition (fun n => Part.some (Nat.unpair n).1) (waitFor (choiceTest u) x)

theorem first_prog {u} (hu : Primrec u) : Program (firstAnswer u) :=
  (show Program (fun _ n => Part.some (Nat.unpair n).1) from
    Reads.prim (u := fun n => (Nat.unpair n).1) (by fun_prop)).comp
    (wait_prog (u := choiceTest u) (by unfold choiceTest; fun_prop))

theorem first_mem {u : (ℕ × ℕ) × ℕ → Test} {x : Tape} {n m : ℕ}
    (h : m ∈ firstAnswer u x n) : ∃ s, yes (given x) (u ((n,m),s)) := by
  obtain ⟨i,hi,hm⟩ := Part.mem_bind_iff.mp h
  have he : m = (Nat.unpair i).1 := Part.mem_some_iff.mp hm
  subst m
  exact ⟨_,wait_ok hi⟩

theorem first_dom {u : (ℕ × ℕ) × ℕ → Test} {x : Tape} {n m s : ℕ}
    (h : yes (given x) (u ((n,m),s))) : (firstAnswer u x n).Dom := by
  have hd : (waitFor (choiceTest u) x n).Dom := wait_dom.mpr
    ⟨Nat.pair m s,by simpa only [choiceTest,Nat.unpair_pair] using h⟩
  obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp hd
  exact Part.dom_iff_mem.mpr ⟨_,Part.mem_bind_iff.mpr ⟨i,hi,Part.mem_some _⟩⟩

theorem search_program {p : ℕ × ℕ → Tape → Prop} (hp : Search p) :
    ∃ g : Family, Program g ∧
      (∀ x n m, m ∈ g x n → p (n,m) x) ∧
      (∀ x n m, p (n,m) x → (g x n).Dom) := by
  obtain ⟨q,⟨u,hu,h⟩,he⟩ := hp
  exact ⟨firstAnswer u,first_prog hu,
    fun x n m hm => (he _ _).mp ((h _ _).mpr (first_mem hm)),
    fun x n m hm => by
      obtain ⟨s,hs⟩ := (h _ _).mp ((he _ _).mpr hm)
      exact first_dom hs⟩

theorem graph_program {g : Family} (hg : Oracle.Graph g) : Program g := by
  obtain ⟨p,hp,hs,hd⟩ := search_program hg
  have he : p = g := by
    funext x n
    refine Part.ext fun m => ⟨hs x n m,fun hm => ?_⟩
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (hd x n m hm)
    exact (Part.mem_unique (hs x n v hv) hm) ▸ hv
  exact he ▸ hp

/-- A universal partial evaluation obtained by deterministic search through
the graphs of all c.e. relations. -/
theorem numbering_exists : Nonempty Numbering := by
  let r := fun a : ℕ × ℕ => fun x : Tape =>
    accepts (parse Code (Nat.unpair a.1).1) ((Nat.unpair a.1).2,a.2) (given x)
  have hr : Search r :=
    ⟨_,accept_pos (f := fun a : ℕ × ℕ => parse Code (Nat.unpair a.1).1)
      (g := fun a => ((Nat.unpair a.1).2,a.2)) (by fun_prop) (by fun_prop),fun _ _ => Iff.rfl⟩
  obtain ⟨u,hu,hs,hd⟩ := search_program hr
  let Φ := fun e (x : Tape) n => u x (Nat.pair e n)
  refine ⟨Φ,?_,?_⟩
  · simpa only [Φ,Nat.pair_unpair] using hu
  intro P hP
  have ht := hP.graph.use (u := fun a : ℕ × ℕ × ℕ => Nat.pair a.1 a.2.1)
    (v := fun a => a.2.2) (by fun_prop) (by fun_prop)
  obtain ⟨q,hq,he⟩ := ht
  obtain ⟨c,hc,hc'⟩ := hq.compile
  let j := fun a => encode (c a)
  have eq : ∀ a n m x, r (Nat.pair (j a) n,m) x ↔ m ∈ P x (Nat.pair a n) := by
    intro a n m x
    simp only [r,Nat.unpair_pair,j,parse_enc,hc',he]
  refine ⟨j,by unfold j; fun_prop,fun a x n => Part.ext fun m => ?_⟩
  refine ⟨fun h => (eq a n m x).mp (hs _ _ _ h),fun h => ?_⟩
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (hd x _ m ((eq a n m x).mpr h))
  have e : v = m := Part.mem_unique ((eq a n v x).mp (hs _ _ _ hv)) h
  exact e ▸ hv

def standard : Numbering := numbering_exists.some
end Choosing

section Interface
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem choose_search [Inhabited A] [Inhabited B] {p : A × B → Tape → Prop}
    (hp : Search p) :
    ∃ q : A × B → Tape → Prop, Search q ∧
      (∀ a b x, q (a,b) x → p (a,b) x) ∧
      (∀ a x, (∃ b, p (a,b) x) → ∃ b, q (a,b) x) ∧
      (∀ a b c x, q (a,b) x → q (a,c) x → b = c) := by
  let r := fun n : ℕ × ℕ => p (parse A n.1,parse B n.2)
  have hr : Search r := hp.pre (f := fun n : ℕ × ℕ => (parse A n.1,parse B n.2)) (by fun_prop)
  obtain ⟨g,hg,hs,hd⟩ := search_program hr
  let q := fun a : A × B => fun x : Tape => ∃ m, m ∈ g x (encode a.1) ∧ parse B m = a.2
  have h : Search q := by
    have h₁ := hg.graph.use (u := fun t : (A × B) × ℕ => encode t.1.1)
      (v := Prod.snd) (by fun_prop) (by fun_prop)
    exact (h₁.and (Query.pure (r := fun t => parse B t.2 = t.1.2) (by fun_prop)).search).ex
  refine ⟨q,h,?_,?_,?_⟩
  · rintro a b x ⟨m,hm,rfl⟩
    simpa only [r,parse_enc] using hs _ _ _ hm
  · rintro a x ⟨b,hb⟩
    obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp (hd x (encode a) (encode b)
      (by simpa [r] using hb))
    exact ⟨_,m,hm,rfl⟩
  · rintro a b c x ⟨m,hm,hb⟩ ⟨n,hn,hc⟩
    exact hb.symm.trans ((congrArg (parse B) (Part.mem_unique hm hn)).trans hc)

theorem search_meas {p : A → Tape → Prop} (hp : Search p) (a : A) :
    MeasurableSet {x | p a x} := by
  obtain ⟨q,⟨u,_,hu⟩,h⟩ := hp
  have eq : {x | p a x} = ⋃ n, event (u (a,n)) := by
    ext x
    rw [mem_setOf_eq,← h,hu,mem_iUnion]
    rfl
  rw [eq]
  exact MeasurableSet.iUnion fun n => (event_clopen _).2.measurableSet

theorem search_stages {p : A → Tape → Prop} (hp : Search p) :
    ∃ u : A × ℕ → Test, Primrec u ∧
      (∀ a x, p a x ↔ ∃ s, yes (given x) (u (a,s))) ∧
      (∀ a x s t, s ≤ t → yes (given x) (u (a,s)) → yes (given x) (u (a,t))) := by
  obtain ⟨q,⟨u,hu,h⟩,e⟩ := hp
  refine ⟨fun a => through u a.1 a.2,by fun_prop,?_,?_⟩
  · intro a x
    simp only [← e,h,yes_through]
    exact ⟨fun ⟨s,hs⟩ => ⟨s,s,le_rfl,hs⟩,fun ⟨_,s,_,hs⟩ => ⟨s,hs⟩⟩
  · intro a x s t hst hs
    obtain ⟨n,hn,h'⟩ := yes_through.mp hs
    exact yes_through.mpr ⟨n,hn.trans hst,h'⟩

theorem search_all {l : A → List B} (hl : Primrec l) {p : A × B → Tape → Prop}
    (hp : Search p) : Search fun a x => ∀ b ∈ l a, p (a,b) x := by
  obtain ⟨q,hq,h⟩ := hp
  exact ⟨_,hq.allList hl,fun a x => by simp only [h]⟩

theorem search_or {p q : A → Tape → Prop} (hp : Search p) (hq : Search q) :
    Search fun a x => p a x ∨ q a x := by
  obtain ⟨r,hr,h⟩ := hp
  obtain ⟨s,hs,h'⟩ := hq
  exact ⟨_,hr.or hs,fun a x => by simp only [h,h']⟩

theorem search_evens {p : A → Tape → Prop} (hp : Search p) :
    Search fun a x => p a (evens x) := by
  obtain ⟨q,⟨u,hu,h⟩,he⟩ := hp
  refine ⟨_,⟨fun a => evenPart (u a),by fun_prop,fun a z => Iff.rfl⟩,?_⟩
  intro a x
  simp only [even_yes,← he,h]

theorem search_odds {p : A → Tape → Prop} (hp : Search p) :
    Search fun a x => p a (odds x) := by
  obtain ⟨q,⟨u,hu,h⟩,he⟩ := hp
  let f := fun b : Atom => lit (2*b.1+1,b.2)
  have e : ∀ x t, yes (given x) (substitute t f) ↔ yes (given (odds x)) t := by
    intro x t
    simp only [yes_sub,f,yes_lit,given,odds]
    rfl
  let r := fun a : A => fun z => ∃ s, yes z (substitute (u (a,s)) f)
  refine ⟨r,⟨fun a => substitute (u a) f,by unfold f; fun_prop,fun a z => Iff.rfl⟩,?_⟩
  intro a x
  simp only [r,e,← he,h]

@[simp] theorem evens_join (x y : Tape) : evens (join x y) = x := funext (join_even x y)
@[simp] theorem odds_join (x y : Tape) : odds (join x y) = y := funext (join_odd x y)

theorem program_pre {P : Family} (h : Program P) {f : ℕ → ℕ} (hf : Primrec f) :
    Program (fun x n => P x (f n)) := by
  apply graph_program
  exact h.graph.use (hf.comp Primrec.fst) Primrec.snd

theorem Numbering.search (Φ : Numbering) {e n m : A → ℕ}
    (he : Primrec e) (hn : Primrec n) (hm : Primrec m) :
    Search (fun a x => m a ∈ Φ.eval (e a) x (n a)) := by
  simpa only [Nat.unpair_pair] using Φ.universal.graph.use (ppair he hn) hm

theorem Numbering.runs (Φ : Numbering) (e : ℕ) : Program (Φ.eval e) :=
  graph_program (Φ.search (Primrec.const _) Primrec.fst Primrec.snd)

theorem Numbering.covers (Φ : Numbering) {P : Family} (hp : Program P) :
    ∃ e, Φ.eval e = P := by
  obtain ⟨j,_,hj⟩ := Φ.smn _ (program_pre hp (f := fun n => (Nat.unpair n).2) (by fun_prop))
  exact ⟨j 0,funext fun x => funext fun n => by simp only [hj,Nat.unpair_pair]⟩

theorem Numbering.at_oracle (Φ : Numbering) {p : PF} {x : Tape}
    (h : p ≤ᵀ oracle x) : ∃ e, Φ.eval e x = p := by
  obtain ⟨P,hP,rfl⟩ := lift_reduction h
  obtain ⟨e,rfl⟩ := Φ.covers hP
  exact ⟨e,rfl⟩
end Interface

end FourDNC
end
