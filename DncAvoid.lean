import DncPrograms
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

/-- Effective compilation of one index per parameter. A multivalued relation
is allowed. Any answer given by the compiled code satisfies it. -/
theorem Numbering.compile (Φ : Numbering) {p : ℕ × ℕ × ℕ → Tape → Prop}
    (hp : Search p) :
    ∃ j : ℕ → ℕ, Primrec j ∧
      (∀ a x n m, m ∈ Φ.eval (j a) x n → p (a,n,m) x) ∧
      (∀ a x n m, p (a,n,m) x → (Φ.eval (j a) x n).Dom) := by
  have h := hp.pre (f := fun t : ℕ × ℕ => ((Nat.unpair t.1).1,(Nat.unpair t.1).2,t.2))
    (by fun_prop)
  obtain ⟨g,hg,hs,hd⟩ := search_program h
  obtain ⟨j,hj,he⟩ := Φ.smn _ hg
  refine ⟨j,hj,?_,?_⟩
  · intro a x n m hm
    rw [he] at hm
    simpa only [Nat.unpair_pair] using hs x (Nat.pair a n) m hm
  · intro a x n m hm
    rw [he]
    exact hd x (Nat.pair a n) m (by simpa only [Nat.unpair_pair] using hm)

variable {Φ : Numbering} {x y z t : Tape}

theorem avoid_search {p : ℕ × ℕ → Tape → Prop} (hp : Search p)
    (ht : ∀ n, ∃ m, p (n,m) y)
    (hs : ∀ n m, p (n,m) y → m ∉ Φ.eval n x n) :
    Avoid Φ x y := by
  obtain ⟨g,hg,h,hd⟩ := search_program hp
  have hdom : ∀ n, ∃ m, m ∈ g y n := by
    intro n
    obtain ⟨m,hm⟩ := ht n
    exact Part.dom_iff_mem.mp (hd y n m hm)
  choose d he using hdom
  have eq : natOracle d = g y := funext fun i => (Part.eq_some_iff.mpr (he i)).symm
  refine ⟨d,eq.symm ▸ hg.run y,?_⟩
  rintro e m hm rfl
  exact hs e _ (h _ _ _ (he e)) hm

theorem Avoid.up (h : Avoid Φ x y) (hy : degree y ≤ degree t) : Avoid Φ x t := by
  obtain ⟨d,hd,h'⟩ := h
  exact ⟨d,TuringReducible.trans hd hy,h'⟩

theorem no_self (Φ : Numbering) (x : Tape) : ¬ Avoid Φ x x := by
  rintro ⟨d,hd,h⟩
  obtain ⟨i,hi⟩ := Φ.at_oracle hd
  exact h i (d i) (by rw [hi]; exact Part.mem_some _) rfl

theorem Avoid.down (h : Avoid Φ z y) (hx : degree x ≤ degree z) : Avoid Φ x y := by
  obtain ⟨F,hF,hx⟩ := Oracle.le_iff.mp hx
  have hu := Φ.search (e := fun a : ℕ × ℕ × ℕ => a.1) (n := Prod.fst)
    (m := fun a => a.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨q,hq,hq'⟩ := hu
  have hp := hq.subst (F := fun _ => F) (hF.pre Primrec.snd)
  let r := fun a : ℕ × ℕ × ℕ => fun v : Tape => q a (F (given v))
  have hr : Search r := ⟨_,hp,fun _ _ => Iff.rfl⟩
  obtain ⟨j,hj,hs,hd⟩ := Φ.compile hr
  obtain ⟨d,hd',hn⟩ := h
  obtain ⟨P,hP,hP'⟩ := lift_reduction hd'
  have he : natOracle (d ∘ j) = (fun a => P y (j a)) := by rw [hP']; rfl
  refine ⟨d ∘ j,he.symm ▸ (program_pre hP hj).run y,?_⟩
  intro e m hm
  have hc : r (e,j e,m) z := by
    rw [show r (e,j e,m) z = q (e,j e,m) (F (given z)) from rfl,hx,hq']
    exact hm
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (hd e z (j e) m hc)
  have hv' := hs e z (j e) v hv
  simp only [r,hx,hq'] at hv'
  have eq := Part.mem_unique hv' hm
  exact eq ▸ hn _ v hv

theorem avoid_iff : Avoid Φ x y ↔
    ∃ i, ∀ n, ∃ m, m ∈ Φ.eval i y n ∧ m ∉ Φ.eval n x n := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨i,he⟩ := Φ.at_oracle hd
    exact ⟨i,fun n => ⟨d n,by rw [he]; exact Part.mem_some _,fun hh => h n _ hh rfl⟩⟩
  · rintro ⟨i,h⟩
    choose d hd hn using h
    have eq : natOracle d = Φ.eval i y :=
      funext fun n => (Part.eq_some_iff.mpr (hd n)).symm
    refine ⟨d,eq.symm ▸ (Φ.runs i).run y,?_⟩
    rintro e m hm rfl
    exact hn e hm

section Borel
variable {Ω : Type*} [MeasurableSpace Ω] {u v : Ω → Tape}

theorem measurable_avoid (Φ : Numbering) (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {a | Avoid Φ (u a) (v a)} := by
  have e : {a | Avoid Φ (u a) (v a)} =
      ⋃ i, ⋂ n, ⋃ m, {a | m ∈ Φ.eval i (v a) n} ∩ {a | m ∈ Φ.eval n (u a) n}ᶜ := by
    ext a
    simp only [mem_setOf_eq,avoid_iff,mem_iUnion,mem_iInter,mem_inter_iff,mem_compl_iff]
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun m =>
      ((search_meas (Φ.runs i).graph (n,m)).preimage hv).inter
        ((search_meas (Φ.runs n).graph (n,m)).preimage hu).compl

theorem measurable_le (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {a | degree (u a) ≤ degree (v a)} := by
  have hmeas : ∀ i, MeasurableSet {a | machines i (given (v a)) = given (u a)} := by
    intro i
    have e : {a | machines i (given (v a)) = given (u a)} =
        ⋂ k : ℕ, ⋃ b : Bool, {a | machines i (given (v a)) k = some b} ∩
          {a | u a k = b} := by
      ext a
      simp only [mem_setOf_eq,mem_iInter,mem_iUnion,mem_inter_iff]
      constructor
      · intro h k
        exact ⟨u a k,congrFun h k,rfl⟩
      · intro h
        funext k
        obtain ⟨b,hb,hk⟩ := h k
        rw [hb,given,hk]
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun b =>
      ((positive_open (machines_eff i) (k,b)).measurableSet.preimage hv).inter
        ((measurableSet_singleton b).preimage (measurable_pi_iff.mp hu k))
  have eq : {a | degree (u a) ≤ degree (v a)} =
      ⋃ j, {a | machines j (given (v a)) = given (u a)} := by
    ext a
    rw [mem_setOf_eq,Oracle.le_iff,mem_iUnion]
    exact ⟨machines_exist,fun ⟨j,h⟩ => ⟨_,machines_eff j,h⟩⟩
  rw [eq]; exact MeasurableSet.iUnion hmeas

theorem measurable_join (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => join (u a) (v a) := by
  apply measurable_pi_iff.mpr
  intro n
  by_cases h : n % 2 = 0
  · simpa only [join,if_pos h] using (measurable_pi_iff.mp hu (n / 2))
  · simpa only [join,if_neg h] using (measurable_pi_iff.mp hv (n / 2))

theorem measurable_aug {f : Tape → Tape} (hf : Measurable f) :
    Measurable (augmented f) := measurable_join measurable_id hf

end Borel

theorem join_le : degree (join x y) ≤ degree t ↔ degree x ≤ degree t ∧ degree y ≤ degree t := by
  simp only [Oracle.le_iff]
  exact ⟨fun h => ⟨h.trans (left_join _ _),h.trans (right_join _ _)⟩,
    fun h => h.1.merge h.2⟩

theorem below_join (x y : Tape) : degree x ≤ degree (join x y) :=
  Oracle.le_iff.mpr (left_join _ _)

theorem disjoint_events (Φ : Numbering) (f : Tape → Tape) (x : Tape)
    (h : degree (f x) ≤ degree x) : ¬ Avoid Φ x (augmented f x) :=
  fun h' => no_self Φ x (h'.up (join_le.mpr ⟨le_rfl,h⟩))

end FourDNC
end
