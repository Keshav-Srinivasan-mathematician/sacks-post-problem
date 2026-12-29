-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Freeze

/-! # Excluding labels by changing coordinates before minimization

A compact relation represents a possibly multivalued change of
coordinates. The exceptional inputs are harmless if the order comparison
holds at the two random points actually selected. The construction
minimizes in the new coordinates, retaining positive measure in the
original random parameter. It therefore uses stability at the base.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 800

namespace Mark
open Least ML

variable {I : Type} [Countable I] [LinearOrder I]

/-- R relates the original mark m to the new coordinate z, at r. -/
structure Change (I : Type) [Countable I] [LinearOrder I] where
  R : Set ((Tape × Cube I) × Cube I)
  regular : Set (Cube I)
  closed : IsClosed R
  full : ∀ᵐ m ∂fair I, m ∈ regular
  order : ∀ ⦃r m z⦄, m ∈ regular → z ∈ regular → ((r,m),z) ∈ R →
    ∀ ⦃m' z'⦄, ((r,m'),z') ∈ R → Before z' z → Before m' m
  small : ∀ n, ∃ k, ∀ r, ∀ U : Set (Cube I), IsOpen U → fair I U ≤ cost k →
    fair I {m | ∀ z, ((r,m),z) ∈ R → z ∈ U} ≤ cost n

namespace Change

def Diffuses (T : Change I) (f : Cube I → Tape) (B : Set (Cube I)) :=
  ∀ᵐ z ∂fair I, ∀ y : Tape, ∀ᵐ r ∂coin, ∀ m ∈ T.regular, ((r,m),z) ∈ T.R → m ∈ B → f m ≠ y

def moved (T : Change I) (K : Set ((Tape × Tape) × Cube I)) :=
  {q : (Tape × Tape) × Cube I | ∃ m, (q.1,m) ∈ K ∧ ((q.1.2,m),q.2) ∈ T.R}

theorem moved_closed (T : Change I) {K} (hk : IsClosed K) : IsClosed (T.moved K) := by
  apply closed_exists (S := {q : ((Tape × Tape) × Cube I) × Cube I |
    (q.1.1,q.2) ∈ K ∧ ((q.1.1.2,q.2),q.1.2) ∈ T.R})
  rw [setOf_and]
  exact (hk.preimage (by fun_prop)).inter (T.closed.preimage (by fun_prop))

theorem good (T : Change I) :
    Cone fun v => ∀ r, degree r ≤ degree v → ∀ m, Good (fair I) v m →
      m ∈ T.regular ∧ ∃ z, z ∈ T.regular ∧ ((r,m),z) ∈ T.R ∧ Good (fair I) v z := by
  have h0 := avoids_null (fair I) (ae_iff.mp T.full)
  apply (h0.and (good_relation (fair I) (fair I) T.closed T.small)).mono
  rintro v ⟨hv,h⟩ r hr m hm
  obtain ⟨z,hz,hg⟩ := h r hr m hm
  exact ⟨by_contra (hv m hm),z,by_contra (hv z hg),hz,hg⟩

theorem move_min (T : Change I) {K} {x r m z}
    (hm : Minimum {y | ((x,r),y) ∈ K} m)
    (hm' : m ∈ T.regular) (hz' : z ∈ T.regular) (hR : ((r,m),z) ∈ T.R) :
    Minimum {z | ((x,r),z) ∈ T.moved K} z := by
  refine ⟨⟨m,hm.1,hR⟩,?_⟩
  rintro z' ⟨m',hm'',hR'⟩ hlt
  exact hm.2 _ hm'' (T.order hm' hz' hR hR' hlt)

end Change

variable [WellFoundedLT I] {A : Field} {f : Cube I → Tape} {B : Set (Cube I)}

def Witness (A : Field) (f : Cube I → Tape) (i : ℕ) (v : Tape) :=
  Valid I i v ∧ f (item I i v) ∈ A v

theorem witness_meas (ha : BorelField A) (hf : Measurable f) (i) :
    MeasurableSet {v | Witness A f i v} :=
  (valid_meas i).inter (ha.preimage (measurable_id.prodMk (hf.comp (item_meas i))))

/-- A fixed Borel list can be handled one entry at a time. -/
def Excludes (A : Field) (f : Cube I → Tape) :=
  Cone fun x => ∀ m, Mark x m → f m ∉ A x

theorem witness_of_not_excludes (h : ¬Excludes A f) : ∃ i, Cofinal (Witness A f i) := by
  apply cofinal_index
  intro b
  obtain ⟨x,hx,hh⟩ := not_cone_iff.mp h b
  push_neg at hh
  obtain ⟨m,hm,he⟩ := hh
  obtain ⟨i,hv,rfl⟩ := index_of hm
  exact ⟨x,hx,i,hv,he⟩

variable {T : Change I}

theorem change_excludes (hi : Invariant A) (hs : Stable A) (hc : Small A)
    (hd : ∀ i, Decided (PointGame (Witness A f i)))
    (hb : Cone fun x => ∀ m, Mark x m → f m ∈ A x → m ∈ B)
    (ht : T.Diffuses f B) : Excludes A f := by
  by_contra he
  obtain ⟨i,hw⟩ := witness_of_not_excludes he
  obtain ⟨g,hg,hg',_,hg''⟩ := point_map hw (hd i)
  let v := fun x r => g (weave x r)
  let m := fun x r => item I i (v x r)
  let K := {q : (Tape × Tape) × Cube I | q.2 ∈ source I i (v q.1.1 q.1.2)}
  have hK : IsClosed K := (source_closed i).preimage
    ((hg.comp (weave_ct (by fun_prop) (by fun_prop))).prodMk continuous_snd)
  have h₁ := freeze (T.moved_closed hK) isClosed_univ (by simp)
  have h₂ := avoids_null (fair I) (ae_iff.mp ht)
  obtain ⟨a,ha⟩ := (hg''.and (hb.and T.good))
  obtain ⟨x,hx,hxs,hxf,hxt⟩ :=
    ((Cone.up a).and (hs.and (h₁.and h₂))).exists
  have h : ∀ r, m x r ∈ B ∧ f (m x r) ∈ A (weave x r) ∧ m x r ∈ T.regular ∧
      ∃ z, ((r,m x r),z) ∈ T.R ∧ Good (fair I) (weave x r) z ∧
        Minimum {z | ((x,r),z) ∈ T.moved K} z := by
    intro r
    obtain ⟨he,hb',hgood⟩ := ha (weave x r) (hx.trans (left x r))
    obtain ⟨hv,hf⟩ := hg' (weave x r)
    have hm : Mark (weave x r) (m x r) := (inv he _).mpr (valid_mark hv)
    have hf' : f (m x r) ∈ A (weave x r) := (hi he).symm ▸ hf
    obtain ⟨hr,z,hz,hrz,hgz⟩ := hgood r (right x r) _ hm.1
    exact ⟨hb' _ hm hf',hf',hr,z,hrz,hgz,T.move_min (valid_min hv) hr hz hrz⟩
  obtain ⟨z,hz,hpos⟩ := hxf (fun r _ _ => by
    obtain ⟨_,_,_,z,_,hz,hz'⟩ := h r
    exact ⟨z,hz',hz⟩)
  have hnull : ∀ y : Tape, ∀ᵐ r ∂coin,
      ∀ a ∈ T.regular, ((r,a),z) ∈ T.R → a ∈ B → f a ≠ y :=
    by_contra (hxt z hz.1)
  have hev := (ae_ball_iff (hc x)).mpr (fun y _ => hnull y)
  apply hpos.ne'
  apply measure_mono_null _ (ae_iff.mp (hxs.and hev))
  rintro r ⟨_,_,hmin⟩ ⟨hA,hmiss⟩
  obtain ⟨hm,hf,hr,z',hrz,_,hmin'⟩ := h r
  have he := unique hmin' hmin
  exact hmiss _ (hA ▸ hf) _ hr (he ▸ hrz) hm rfl

theorem borel_change_excludes (hi : Invariant A) (hs : Stable A) (hc : Small A)
    (ha : BorelField A) (hf : Measurable f)
    (hb : Cone fun x => ∀ m, Mark x m → f m ∈ A x → m ∈ B)
    (ht : T.Diffuses f B) : Excludes A f :=
  change_excludes hi hs hc (fun i => point_decided (witness_meas ha hf i)) hb ht

#print axioms borel_change_excludes
end Mark

end Martin
end
