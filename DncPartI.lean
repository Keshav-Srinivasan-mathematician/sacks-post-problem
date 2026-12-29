import DncCone
import MartinBorel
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

/-! The separate consequence using the supplied proof of Borel Part I. -/

variable {B : Tape} {f : Tape → Tape}

def ConstantDegree (f : Tape → Tape) :=
  ∃ y : Tape, OnCone (fun x => degree (f x) = degree y)
def IdentityDegree (f : Tape → Tape) :=
  OnCone (fun x => degree (f x) = degree x)
def StrictDNC (Φ : Numbering) (f : Tape → Tape) :=
  OnCone (fun x => degree x < degree (f x) ∧ Avoid Φ x (f x))

theorem part_one (hf : Measurable f) (hi : InvariantOn B f) :
    ConstantDegree f ∨ OnCone (fun x => degree x ≤ degree (f x)) := by
  let g := fun x => f (join B x)
  have hg : Measurable g := hf.comp (measurable_join measurable_const measurable_id)
  have hG : @Measurable _ _ (borel Tape) (borel Tape) g := by
    rwa [← BorelSpace.measurable_eq (α := Tape)]
  have h : ∀ x y, Martin.bits x ≡ᵀ Martin.bits y → Martin.bits (g x) ≡ᵀ Martin.bits (g y) :=
    fun x y hxy => (bits_eq _ _).mpr (hi _ _ (below_join B x) (below_join B y)
      (join_eq rfl ((bits_eq _ _).mp hxy)))
  have he (x : Tape) (hx : degree B ≤ degree x) : degree (f x) = degree (g x) :=
    hi _ _ hx (below_join B x) (join_collapse hx).symm
  rcases Martin.martin_borel g hG h with ⟨C,y,hC⟩ | ⟨C,hC⟩
  · exact Or.inl ⟨y,join B C,fun x hx => (he x (join_le.mp hx).1).trans
      ((bits_eq _ _).mp (hC x (join_le.mp hx).2))⟩
  · exact Or.inr ⟨join B C,fun x hx => (show degree x ≤ degree (g x) from
      hC x (join_le.mp hx).2).trans (he x (join_le.mp hx).1).ge⟩

theorem constant_not_above (hc : ConstantDegree f) (hd : OnCone fun x => degree x ≤ degree (f x)) :
    False := by
  obtain ⟨y,hy⟩ := hc
  obtain ⟨x,⟨hx,h⟩,ha⟩ := ((hy.and hd).and (OnCone.above (jump y))).nonempty
  exact (Oracle.strict y).not_ge (ha.trans (h.trans hx.le))

/-- Exactly one of the three stated behaviors holds on a cone. -/
theorem corollary_13_1 (Φ : Numbering) (hf : Measurable f) (hi : InvariantOn B f) :
    (ConstantDegree f ∨ IdentityDegree f ∨ StrictDNC Φ f) ∧
    ¬ (ConstantDegree f ∧ IdentityDegree f) ∧
    ¬ (ConstantDegree f ∧ StrictDNC Φ f) ∧
    ¬ (IdentityDegree f ∧ StrictDNC Φ f) := by
  refine ⟨?_,?_,?_,?_⟩
  · rcases part_one hf hi with h | h
    · exact Or.inl h
    right
    rcases on_cone_alternatives Φ hf hi.aug with hl | hh
    · exact Or.inl ((hl.and h).mono fun _ e => le_antisymm e.1 e.2)
    · right
      refine (h.and hh).mono fun x a => ?_
      exact ⟨lt_of_le_not_ge a.1 (fun he => disjoint_events Φ f x he a.2),
        a.2.up (join_collapse a.1).le⟩
  · rintro ⟨hc,hi'⟩
    exact constant_not_above hc (OnCone.mono hi' fun _ h => h.ge)
  · rintro ⟨hc,hs⟩
    exact constant_not_above hc (OnCone.mono hs fun _ h => h.1.le)
  · rintro ⟨hi',hs⟩
    obtain ⟨x,h,h'⟩ := (OnCone.and hi' hs).nonempty
    exact h'.1.not_ge h.le

end FourDNC
end
