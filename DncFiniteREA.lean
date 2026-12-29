import DncMarkers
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

/-! Relative finite REA completeness. The diagonal program searches
for any candidate top oracle with a certificate and all the required
markers. Agreement makes its answer unique, even among candidates
which do not give the true tower. -/

namespace Tower

abbrev Tests := (ℕ × ℕ) × ℕ → Test

def Certified (us : Stack) (J : Listing) (u : Tests) (w : Word) (e m : ℕ) (x : Tape) :=
  ∃ z, base us z = x ∧ ∃ v : ℕ × ℕ,
    yes (given z) (u ((e,m),v.1)) ∧
    Route us J us.length w (useOf (u ((e,m),v.1))) v.2 z

theorem certified_search (us : Stack) (J : Listing) {u : Tests} (hu : Primrec u) :
    Search fun a : ℕ × ℕ × ℕ => fun x =>
      Certified us J u (parse Word a.1) a.2.1 a.2.2 x := by
  let t := fun d : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => u (d.1.2,d.2.1)
  have ht : Primrec t := hu.comp (by fun_prop)
  have hq : Query fun d z => yes (given z) (t d) := ⟨_,ht,fun _ _ => Iff.rfl⟩
  have hr := route_search us J us.length
    (w := fun d : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => parse Word d.1.1) ((parse_pr Word).comp (g := fun d : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => d.1.1) (by fun_prop))
    (useOf_pr.comp ht) (Primrec.snd.comp Primrec.snd)
  exact search_bottom us (hq.search.and hr).ex

theorem unique {us : Stack} {J : Listing} {u : Tests} {w : Word} {e m m' : ℕ} {x : Tape}
    {P : Family} (hs : ∀ a : ℕ × ℕ, ∀ z, a.2 ∈ P z a.1 ↔
      ∃ s, yes (given z) (u (a,s)))
    (h : Certified us J u w e m x) (h' : Certified us J u w e m' x) : m = m' := by
  obtain ⟨z,hz,⟨r,t⟩,hv,hr⟩ := h
  obtain ⟨z',hz',⟨r',t'⟩,hv',hr'⟩ := h'
  have he := agreement us (hz.trans hz'.symm) hr hr'
  rcases le_total (useOf (u ((e,m),r))) (useOf (u ((e,m'),r'))) with h | h
  · have hy : SameBelow (useOf (u ((e,m),r))) z z' :=
      fun i hi => he i (lt_min hi (hi.trans_le h))
    exact Part.mem_unique ((hs (e,m) z').mpr ⟨r,(test_local hy).mp hv⟩)
      ((hs (e,m') z').mpr ⟨r',hv'⟩)
  · have hy : SameBelow (useOf (u ((e,m'),r'))) z z' :=
      fun i hi => he i (lt_min (hi.trans_le h) hi)
    exact Part.mem_unique ((hs (e,m) z).mpr ⟨r,hv⟩)
      ((hs (e,m') z).mpr ⟨r',(test_local hy).mpr hv'⟩)

theorem complete {Φ : Numbering} (us : Stack) (x : Tape) (J : Listing)
    (h : Avoid Φ x (tip us x)) : degree (J.answer x) ≤ degree (tip us x) := by
  by_contra hinc
  obtain ⟨d,hd,hdnc⟩ := h
  obtain ⟨i,hi⟩ := Φ.at_oracle hd
  obtain ⟨u,hu,he,_⟩ := search_stages
    (Φ.search (n := @Prod.fst ℕ ℕ) (Primrec.const i) Primrec.fst Primrec.snd)
  obtain ⟨j,hj,hs,ht⟩ := Φ.compile (certified_search us J hu)
  let idx := fun w : Word => j (encode w)
  have hidx : Primrec idx := hj.comp Primrec.encode
  let g : Facts := fun a => u ((idx a.1,a.2.1),a.2.2)
  have hg : Primrec g := hu.comp (by fun_prop)
  have hall (l : Word) : ∃ v, yes (given (tip us x)) (g (l,v)) := by
    have hm : d (idx l) ∈ Φ.eval i (tip us x) (idx l) := by rw [hi]; exact Part.mem_some _
    obtain ⟨r,hr⟩ := (he (idx l,d (idx l)) _).mp hm
    exact ⟨(d (idx l),r),hr⟩
  obtain ⟨w,⟨m,r⟩,t,_,hm,hroute⟩ := force_route J us x hinc hg hall us.length []
  have hval : m = d (idx w) := by
    have h₁ : m ∈ Φ.eval i (tip us x) (idx w) := (he (idx w,m) _).mpr ⟨r,hm⟩
    rw [hi] at h₁
    exact Part.mem_some_iff.mp h₁
  have hc : Certified us J u (parse Word (encode w)) (idx w) m x := by
    rw [parse_enc]
    exact ⟨tip us x,base_tip _ _,(r,t),hm,hroute⟩
  have hdom := ht (encode w) x (idx w) m hc
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hdom
  have hc' := hs (encode w) x (idx w) v hv
  have eq := unique (P := Φ.eval i) he hc hc'
  exact hdnc (idx w) v hv (hval.symm.trans eq)

end Tower

/-- The finite REA completeness criterion, proved here also for the
zero-level case, in which diagonal avoidance is impossible. -/
theorem finite_rea_complete {Φ : Numbering} {x z : Tape} (hz : FiniteREA x z)
    (ha : Avoid Φ x z) : degree (jump x) ≤ degree z := by
  obtain ⟨us,he⟩ := hz
  obtain ⟨J,hJ⟩ := jump_ce.list
  rw [← hJ,he]
  exact Tower.complete us x J (ha.up he.le)

theorem finite_rea_pointwise {Φ : Numbering} {f : Tape → Tape} {x z : Tape}
    (ha : Avoid Φ x (augmented f x)) (hz : FiniteREA x z)
    (h : degree (augmented f x) ≤ degree z) :
    degree (jump x) ≤ degree z :=
  finite_rea_complete hz (ha.up h)

end FourDNC
end
