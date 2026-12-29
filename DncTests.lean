import DncPacking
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

/-! Certified comparisons of finite sums from a name. A strict
inequality can be witnessed by one precision, using an explicit bound
on the accumulated error. -/

variable {A : Type} [Primcodable A] {p : Cube} {L : ℕ}

@[fun_prop] theorem slot_pr {i j : A → ℕ} (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => slot (i a) (j a) := by unfold slot; fun_prop

def Approx (p : Cube) (L : ℕ) (f : A → ℝ) : Prop :=
  ∃ (u : A × ℕ → Tape → ℝ) (k : A → ℕ), QVal u ∧ Primrec k ∧
    ∀ a x, Names p L x → ∀ r, |u (a,r) x - f a| ≤ (k a : ℝ) * rad r

def Recognize (p : Cube) (L : ℕ) (f : A → Prop) : Prop :=
  ∃ t : A → Tape → Prop, Search t ∧ ∀ a x, Names p L x → (t a x ↔ f a)

namespace Approx

variable {f g : A → ℝ}

theorem add (hf : Approx p L f) (hg : Approx p L g) :
    Approx p L fun a => f a + g a := by
  obtain ⟨u,k,hu,hk,h⟩ := hf
  obtain ⟨v,l,hv,hl,h'⟩ := hg
  refine ⟨_,fun a => k a + l a,qadd hu hv,by fun_prop,fun a x hx r => ?_⟩
  rw [add_sub_add_comm,Nat.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h a x hx r) (h' a x hx r))

theorem dyadic {n : A → ℕ} (hn : Primrec n) : Approx p L fun a => rad (n a) :=
  ⟨_,fun _ => 0,rad_q (hn.comp Primrec.fst),Primrec.const _,fun _ _ _ _ => by simp⟩

theorem coord {n : A → ℕ} (hn : Primrec n) : Approx p L fun a => (p (n a) : ℝ) :=
  ⟨_,fun _ => 1,estimate_q L (hn.comp Primrec.fst) Primrec.snd,Primrec.const _,
    fun a x hx r => by simpa using hx (n a) r⟩

theorem scale {n : A → ℕ} (hf : Approx p L f) (hn : Primrec n) :
    Approx p L fun a => rad (n a) * f a := by
  obtain ⟨u,k,hu,hk,h⟩ := hf
  refine ⟨_,k,qmul (rad_q (hn.comp Primrec.fst)) hu,hk,fun a x hx r => ?_⟩
  rw [← mul_sub,abs_mul,abs_of_pos (rad_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (show rad (n a) ≤ 1 from
    pow_le_one₀ (by norm_num) (by norm_num))).trans (h a x hx r)

theorem strict (hf : Approx p L f) (hg : Approx p L g) :
    Recognize p L fun a => f a < g a := by
  obtain ⟨u,k,hu,hk,h⟩ := hf
  obtain ⟨v,l,hv,hl,h'⟩ := hg
  have b := qmul (qadd (QVal.ofNat (hk.comp (@Primrec.fst A ℕ _ _)))
    (QVal.ofNat (hl.comp Primrec.fst))) (rad_q Primrec.snd)
  refine ⟨_,((qadd hu b).lt hv).search.ex,fun a x hx => ?_⟩
  change (∃ r, u (a,r) x + ((k a:ℝ) + l a) * rad r < v (a,r) x) ↔ _
  constructor
  · rintro ⟨r,hr⟩
    linarith [(abs_le.mp (h a x hx r)).1,(abs_le.mp (h' a x hx r)).2]
  · intro ht
    have hd := rad_zero.const_mul (2*((k a:ℝ) + l a))
    rw [mul_zero] at hd
    obtain ⟨r,hr⟩ := (hd.eventually (gt_mem_nhds (sub_pos.mpr ht))).exists
    change 2*((k a:ℝ) + l a) * rad r < g a - f a at hr
    exact ⟨r,by linarith [(abs_le.mp (h a x hx r)).2,(abs_le.mp (h' a x hx r)).1]⟩

theorem sum_list (w : List Word) (f : Word → ℝ) (hw : w.Nodup) :
    ∑ i ∈ Finset.range w.length, f (w.getD i []) = ∑ v ∈ w.toFinset, f v := by
  rw [List.sum_toFinset _ hw]
  induction w with
  | nil => simp
  | cons v w ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.map_cons,List.sum_cons]
    simp [List.getD_eq_getElem?_getD] at ih ⊢
    exact (congrArg (· + f v) (ih hw.of_cons)).trans (add_comm _ _)

theorem weights {e : A → ℕ} {l : A → List Word}
    (he : Primrec e) (hl : Primrec l) (hd : ∀ a, (l a).Nodup) :
    Approx p L fun a => mass p (e a) (l a).toFinset := by
  let i := fun a j => slot (e a+1) (encode ((l a).getD j []))
  have ht := estimate_q L (k := fun b : (A × ℕ) × ℕ => i b.1.1 b.2)
    (r := fun b => b.1.2) (by unfold i; fun_prop) (by fun_prop)
  refine ⟨_,fun a => (l a).length,ht.sum (m := fun b => (l b.1).length)
    (by fun_prop),by fun_prop,fun a x hx r => ?_⟩
  dsimp only [mass]
  rw [← sum_list _ (fun v => weight p (e a) (encode v)) (hd a),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (l a).length, rad r :=
      Finset.sum_le_sum (fun j _ => hx (i a j) r)
    _ = _ := by simp

end Approx

theorem recognizes_light {e n r : A → ℕ} {w : A → Word}
    (he : Primrec e) (hn : Primrec n) (hr : Primrec r) (hw : Primrec w) :
    Recognize p L fun a => Light p (e a) (n a) (r a) (w a) := by
  have hb := Approx.weights (p := p) (L := L) he
    (l := fun a => balls (n a+1) (r a) (w a)) (by fun_prop) (fun _ => balls_nodup _ _ _)
  have hv := Approx.weights (p := p) (L := L) he
    (l := fun a => vocab (n a+1)) (by fun_prop) (fun _ => vocab_nodup _)
  exact hb.strict (((Approx.dyadic (n := fun a => n a+1) (by fun_prop)).add hv).scale
    (n := fun a => e a+4) (by fun_prop))

theorem recognizes_half {Φ : Numbering} {B : Tape} (hp : Majorant Φ B p)
    {u v : A → Test} (hu : Primrec u) (hv : Primrec v) :
    Recognize p L fun a => (law p).real (event (u a)) / 2 < (law p).real (event (v a)) := by
  have h₁ := Approx.coord (p := p) (L := L) (n := fun a => slot 0 (encode (u a))) (by fun_prop)
  have h₂ := Approx.coord (p := p) (L := L) (n := fun a => slot 0 (encode (v a))) (by fun_prop)
  simpa [hp.clopen,rad,div_eq_inv_mul] using (h₁.scale (Primrec.const 1)).strict h₂

end FourDNC
end
