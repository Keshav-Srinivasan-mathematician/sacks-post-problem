-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Names

/-! # Randomized names with a unique real parameter

One uniform random shift is enough for all the rational comparisons.
Every fixed parameter has almost surely unambiguous comparisons. The
closed relation includes the boundary choices, but still determines
the underlying parameter uniquely.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

namespace Estimates.Pack
variable {J : Type} (C : Pack J)

def sample (b : Tape) (p : Box J) (r : Tape) :=
  weave b (weave r (C.code (comparisons p r)))

@[simp] theorem base (b p r) : even (C.sample b p r) = b := even_weave _ _
@[simp] theorem draw (b p r) : even (odd (C.sample b p r)) = r := by simp [sample]

theorem base_le (b p r) : degree b ≤ degree (C.sample b p r) := left _ _
theorem draw_le (b p r) : degree r ≤ degree (C.sample b p r) :=
  (left r _).trans (right b _)

theorem sample_ct {X : Type} [TopologicalSpace X] {b : X → Tape} {p : X → Box J}
    {r : X → Tape} {x : X} (hb : ContinuousAt b x) (hp : ContinuousAt p x)
    (hr : ContinuousAt r x) (h : Clean (p x) (r x)) :
    ContinuousAt (fun y => C.sample (b y) (p y) (r y)) x := by
  have hw : Continuous (fun q : Tape × Tape => weave q.1 q.2) :=
    weave_ct continuous_fst continuous_snd
  have ht := (comparisons_ct h).comp (f := fun y => (p y,r y)) (hp.prodMk hr)
  have hn := C.code_ct.continuousAt.comp ht
  exact hw.continuousAt.comp (hb.prodMk (hw.continuousAt.comp (hr.prodMk hn)))

theorem sample_meas [Countable J] {X : Type} [MeasurableSpace X] {b : X → Tape}
    {p : X → Box J} {r : X → Tape} (hb : Measurable b) (hp : Measurable p) (hr : Measurable r) :
    Measurable (fun y => C.sample (b y) (p y) (r y)) := by
  have hw : Measurable (fun q : Tape × Tape => weave q.1 q.2) :=
    (weave_ct continuous_fst continuous_snd).measurable
  exact hw.comp (hb.prodMk (hw.comp (hr.prodMk
    (C.code_ct.measurable.comp (comparisons_meas.comp (hp.prodMk hr))))))

def bit (t : Tape) (z : J × ℚ) := C.read (odd (odd t)) z

def Compat (t : Tape) (p : Box J) :=
  ∀ z : J × ℚ, (C.bit t z = true ∧ (z.2:ℝ) ≤ offset p (even (odd t)) z.1) ∨
    (C.bit t z = false ∧ offset p (even (odd t)) z.1 ≤ (z.2:ℝ))

theorem sample_compat (b p r) : C.Compat (C.sample b p r) p := by
  intro z
  simp only [bit,sample,odd_weave,even_weave,C.read_code,comparisons,flag]
  rcases lt_or_ge (z.2:ℝ) (offset p r z.1) with h|h
  · exact Or.inl ⟨decide_eq_true h,h.le⟩
  · exact Or.inr ⟨decide_eq_false h.not_gt,h⟩

theorem compat_closed : IsClosed {q : Tape × Box J | C.Compat q.1 q.2} := by
  unfold Compat
  rw [setOf_forall]
  apply isClosed_iInter
  intro z
  have hb : Continuous (fun q : Tape × Box J => C.bit q.1 z) :=
    (continuous_apply z).comp (C.read_ct.comp (odd_ct.comp (odd_ct.comp continuous_fst)))
  have hx : Continuous (fun q : Tape × Box J => offset q.2 (even (odd q.1)) z.1) :=
    (offset_ct _).comp (continuous_snd.prodMk (even_ct.comp (odd_ct.comp continuous_fst)))
  rw [setOf_or,setOf_and,setOf_and]
  exact ((isClosed_eq hb continuous_const).inter (isClosed_le continuous_const hx)).union
    ((isClosed_eq hb continuous_const).inter (isClosed_le hx continuous_const))

theorem compat_le {t : Tape} {p q : Box J} (hp : C.Compat t p) (hq : C.Compat t q) :
    p ≤ q := by
  intro j
  change (p j).val ≤ (q j).val
  by_contra! h
  have hh : offset q (even (odd t)) j < offset p (even (odd t)) j := sub_lt_sub_right h _
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hh
  have he : C.bit t (j,a) = false :=
    ((hq (j,a)).resolve_left (fun h => ha.not_ge h.2)).1
  have he' : C.bit t (j,a) = true :=
    ((hp (j,a)).resolve_right (fun h => ha'.not_ge h.2)).1
  exact Bool.false_ne_true (he.symm.trans he')

theorem compat_unique {t : Tape} {p q : Box J} (hp : C.Compat t p) (hq : C.Compat t q) :
    p = q := le_antisymm (C.compat_le hp hq) (C.compat_le hq hp)

def domain := {t | ∃ p, C.Compat t p}

theorem domain_closed : IsClosed C.domain := closed_exists C.compat_closed

def value (t : C.domain) : Box J := t.property.choose

theorem value_eq {t p} (h : C.Compat t p) (ht : t ∈ C.domain) : C.value ⟨t,ht⟩ = p :=
  C.compat_unique ht.choose_spec h

theorem value_ct : Continuous C.value := by
  rw [continuous_iff_isClosed]
  intro S hs
  have he : C.value ⁻¹' S = {x : C.domain | ∃ p, C.Compat x.val p ∧ p ∈ S} := by
    ext x
    constructor
    · exact fun hx => ⟨_,x.property.choose_spec,hx⟩
    · rintro ⟨p,hp,h⟩
      change C.value x ∈ S
      rwa [C.value_eq hp x.property]
  rw [he]
  apply closed_exists (S := {q : C.domain × Box J | C.Compat q.1.val q.2 ∧ q.2 ∈ S})
  rw [setOf_and]
  exact (C.compat_closed.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).inter
      (hs.preimage continuous_snd)

#print axioms value_ct
#print axioms sample_ct
end Estimates.Pack

end Martin
end
