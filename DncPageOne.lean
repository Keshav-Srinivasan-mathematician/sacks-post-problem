import FourPageOne
import DncDetails
open MeasureTheory Set TopologicalSpace
open Filter hiding join
open SacksChecks SacksChecks.Effective SacksChecks.Effective.Oracle
open scoped Computability Topology Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace FourDNC

/-! Explicit comparison with the printed coordinates and with an arbitrary
acceptable enumeration. Only computable specialization is used here. -/

section Coordinates
open Grid Effective.Coordinates

theorem gen_specified : PageOne.Specified gen := by
  have hs (u : Track) : Grid.turn code 0 u = PageOne.swapRow u := by
    rw [turn_apply]
    simp only [step_apply,Nat.cast_zero,neg_zero,add_zero,Prod.mk.eta]
    by_cases h : u.1 = 0
    · rw [exchange,PageOne.swapRow,dif_pos h,if_pos h]; rfl
    · rw [exchange,PageOne.swapRow,dif_neg h,if_neg h]; rfl
  intro u v k
  have eq (b a : Bool) : gen b a (PageOne.pos u v k) =
      enc (Four.axis b (letter code (Four.gen a)) (u,v,k)) := by
    change enc (Four.axis b (letter code (Four.gen a)) (enc.symm (enc (u,v,k)))) = _
    rw [Equiv.symm_apply_apply]
  simp only [eq,Four.axis,Four.gen,letter]
  change enc (step (-1) u,v,k) = enc (PageOne.back u,v,k) ∧
    enc (turn code 0 u,v,k) = enc (PageOne.swapRow u,v,k) ∧
    enc (u,step (-1) v,k) = enc (u,PageOne.back v,k) ∧
    enc (u,turn code 0 v,k) = enc (u,PageOne.swapRow v,k)
  simp only [hs,step_apply,PageOne.back,sub_eq_add_neg,and_self]

theorem gen_distinct : Function.Injective (fun t : Bool × Bool => gen t.1 t.2) := by
  let u : Track := (2,0)
  let j := PageOne.pos u u 0
  have s := gen_specified u u 0
  have d : ∀ a b c d : Bool, gen a b j = gen c d j → (a,b) = (c,d) := by
    intro a b c d
    dsimp only [j]
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [s.1,s.2.1,s.2.2.1,s.2.2.2] <;> decide
  rintro ⟨a,b⟩ ⟨c,d'⟩ h
  exact d a b c d' (congrArg (fun f : Equiv.Perm ℕ => f j) h)

theorem law_explicit (p : Cube) : law p = PageOne.law p := by
  rw [law_product]; rfl

end Coordinates

theorem page_hypotheses (Φ : Numbering) : PageOne.Hypotheses Φ.eval := by
  refine ⟨Φ.universal.run, fun _ _ h => Φ.at_oracle h, ?_, ?_⟩
  · intro i
    obtain ⟨j,hj,h⟩ := Φ.smn _ (Φ.runs i)
    exact ⟨j,hj.to_comp,h⟩
  intro i n
  have h := (Φ.c_e i).ce
  obtain ⟨u,_,hu,_⟩ := search_stages h
  have eq : {x | (Φ.eval i x n).Dom} = ⋃ s, event (u (n,s)) := by
    ext x
    rw [mem_setOf_eq,mem_iUnion,← flag_true (Φ.eval i x n).Dom]
    exact hu n x
  rw [eq]
  exact isOpen_iUnion fun _ => (event_clopen _).2

theorem comp_recursive {q r : PF} (h : q ≤ᵀ r) {a : ℕ → ℕ} (ha : Computable a) :
    (fun n => q (a n)) ≤ᵀ r := by
  have he : (fun n => (Part.some (a n)).bind q) = (fun n => q (a n)) :=
    funext fun n => Part.bind_some (a n) q
  rw [← he]
  exact RecursiveIn.comp h (Partrec.nat_iff.mp ha.partrec).turingReducible

namespace Explicit

variable {Φ : PageOne.ListOfPrograms} (h : PageOne.Hypotheses Φ)
include h

theorem diag (x : Tape) : (fun n => Φ n x n) ≤ᵀ oracle x := by
  simpa only [Nat.unpair_pair] using comp_recursive (h.universal x)
    (show Primrec (fun n : ℕ => Nat.pair n n) by fun_prop).to_comp

theorem indexed (i : ℕ) (x : Tape) : Φ i x ≤ᵀ oracle x := by
  simpa only [Nat.unpair_pair] using comp_recursive (h.universal x)
    (show Primrec (fun n : ℕ => Nat.pair i n) by fun_prop).to_comp

theorem specialize_at {x : Tape} {q : PF} (hq : q ≤ᵀ oracle x) :
    ∃ j, Computable j ∧ ∀ n, Φ (j n) x (j n) = q n := by
  obtain ⟨i,hi⟩ := h.covers x _ (comp_recursive hq
    (show Primrec (fun n => (Nat.unpair n).1) by fun_prop).to_comp)
  obtain ⟨j,hj,he⟩ := h.specialize i
  refine ⟨j,hj,fun n => ?_⟩
  simp only [he,hi,Nat.unpair_pair]

theorem jump_degree (x : Tape) : degree (PageOne.jump Φ x) = degree (jump x) := by
  apply le_antisymm
  · exact domain_complete (diag h x)
  obtain ⟨q,hq,eq⟩ := ce_in jump_ce x
  obtain ⟨j,hj,he⟩ := specialize_at h hq
  have e : jump x = PageOne.jump Φ x ∘ j := by
    rw [eq]
    funext n
    simp only [Function.comp_apply,PageOne.jump,he,domain,flag]
  rw [e]
  exact comp_recursive (TuringReducible.refl (oracle (PageOne.jump Φ x))) hj

theorem dnc_iff (x y : Tape) : PageOne.DNC Φ x y ↔ Avoid standard x y := by
  rw [avoid_intrinsic]
  constructor
  · rintro ⟨d,hd,hd'⟩ q hq
    obtain ⟨j,hj,he⟩ := specialize_at h hq
    refine ⟨d ∘ j,comp_recursive hd hj,?_⟩
    intro n m hm
    exact hd' (j n) m (by rwa [he])
  exact fun ht => ht _ (diag h x)

theorem ce (i : ℕ) (x : Tape) : CEIn x (PageOne.W Φ i x) :=
  ⟨_,indexed h i x,rfl⟩

theorem measurable (i : ℕ) : Measurable (PageOne.W Φ i) := by
  apply measurable_pi_iff.mpr
  intro n
  let s := {x | (Φ i x n).Dom}
  have e : (fun x => PageOne.W Φ i x n) = s.piecewise (fun _ => true) (fun _ => false) := by
    funext x
    by_cases hx : (Φ i x n).Dom <;> simp [PageOne.W,s,Set.piecewise,hx]
  rw [e]
  exact measurable_const.piecewise (h.halting_open i n).measurableSet measurable_const

theorem alternatives_ce {B : Tape} {p : Cube} (hp : Majorant standard B p) (i : ℕ)
    (hi : Symmetry B (PageOne.W Φ i)) :
    Xor' (∀ᵐ x ∂law p, degree (PageOne.W Φ i x) ≤ degree x)
         (∀ᵐ x ∂law p, degree (PageOne.jump Φ x) ≤ degree (join x (PageOne.W Φ i x))) := by
  apply exclusive
  · rcases alternatives hp (measurable h i) hi with a | b
    · exact .inl a
    exact .inr (b.mono fun x hx => by rw [jump_degree h]; exact arslanov (ce h i x) hx)
  intro a b
  obtain ⟨x,hx,hy⟩ := (a.and b).exists
  rw [jump_degree h] at hy
  exact (Oracle.strict x).not_ge (hy.trans (join_le.mpr ⟨le_rfl,hx⟩))

theorem no_intermediate {B : Tape} {p : Cube} (hp : Majorant standard B p) :
    PageOne.NoIntermediate Φ B := by
  rintro ⟨i,hi,hm⟩
  have hv : InvariantOn B (PageOne.W Φ i) := fun x y hx hy he =>
    (bits_eq _ _).mp (hi x y hx hy ((bits_eq _ _).mpr he))
  rcases alternatives_ce h hp i hv.aug.four with ⟨a,_⟩ | ⟨b,_⟩
  · obtain ⟨x,hx,hy⟩ := (hp.on_cone.and a).exists
    exact (hm x hx).1.2 hy
  obtain ⟨x,hx,hy⟩ := (hp.on_cone.and b).exists
  exact (hm x hx).2.2 (hy.trans (join_le.mpr ⟨(hm x hx).1.1,le_rfl⟩))

end Explicit

theorem symmetry_iff (B : Tape) (f : Tape → Tape) :
    PageOne.Symmetry gen B f ↔ Symmetry B f := by
  constructor
  · exact fun h x hx a b => ((bits_eq _ _).mp (h x hx a b)).symm
  · exact fun h x hx a b => (bits_eq _ _).mpr (h x hx a b).symm

/-- The two numbered statements on page 1 using only mathlib in their definitions. -/
theorem page_one : PageOne.TheoremsAB := by
  refine ⟨⟨standard.eval,page_hypotheses _⟩, gen,gen_specified,gen_distinct,gen_pr,fun B => ?_⟩
  obtain ⟨p,hp⟩ := fixed_parameter standard B
  refine ⟨p,?_⟩
  rw [← law_explicit p]
  refine ⟨?_,inferInstance,hp.on_cone,fun Φ h => ⟨?_,?_,Explicit.no_intermediate h hp⟩⟩
  · intro k
    rw [hp.base]
    cases B k <;> simp [Bits.digit]
  · intro f hf hi
    rw [← BorelSpace.measurable_eq (α := ℕ → Bool)] at hf
    simp only [Explicit.dnc_iff h]
    exact hp.dichotomy hf ((symmetry_iff _ _).mp hi)
  · intro i hi
    exact Explicit.alternatives_ce h hp i ((symmetry_iff _ _).mp hi)

end FourDNC
end
