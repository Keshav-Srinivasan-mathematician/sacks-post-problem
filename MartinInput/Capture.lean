-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Transfer

/-! # Stabilization of rounded answers on a dense branch -/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
set_option synthInstance.maxSize 1200

set_option linter.unusedSectionVars false
namespace Mixture
open Estimates Estimates.Survey Cyl
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

variable {F : Forecast μ} {m : X} {R : Rules} {x r y : Tape} {s : Set Tape}
  {j n : ℕ}


theorem Late.succ (h : Late F m R n) : Late F m R (n+1) :=
  fun a ha => h a ((Nat.le_succ _).trans ha)

theorem basic_bits (hs : IsCompact s) (hm : Sound F m) (hn : Late F m R n)
    (hr : ∀ t ∈ s, F.Reports (R.encode x t) m y)
    (h : Big s (7/8) (R.stage x r n).offset r) :
    ∀ i < (R.stage x r n).len, rounded F (endpoint (R.stage x r n).marks) m i = y i :=
  fun i hi => Cover.round (propagate hs hm hn (fun t ht => hr t ht i) r hi) h

theorem mid_bits (hs : IsCompact s) (hm : Sound F m) (hn : Late F m R n)
    (hr : ∀ t ∈ s, F.Reports (R.encode x t) m y)
    (h : Big s (15/16) (R.stage x r n).offset r) :
    ∀ i < (R.plan (R.key x r n)).mid, rounded F (endpoint (R.stage x r n).marks) m i = y i := by
  intro i hi
  obtain ⟨z,hz,hz',hb⟩ := big_children hs.isClosed.measurableSet h true
  have hc := propagate hs hm hn.succ (fun t ht => hr t ht i)
  exact Cover.round (pass_second hs.isClosed.measurableSet
    (hn (R.key x r n) le_rfl) hc hi hz hz') hb

theorem first_child (hs : IsCompact s)
    (h : Big s (15/16) (R.stage x r n).offset r) :
    let a := R.key x r n
    let P := R.plan a
    ∃ d ∈ P.L.options, ∃ t,
      (R.stage x t (n+1)).len = P.len ∧ endpoint (R.stage x t (n+1)).marks = a.next d ∧
      Big s (7/8) (R.stage x t (n+1)).offset t := by
  intro a P
  obtain ⟨z,hz,hz',hb⟩ := big_children hs.isClosed.measurableSet h false
  obtain ⟨t,ht,ht'⟩ := P.L.big hs.isClosed.measurableSet hb
  have he : t a.site.offset = false := (ht _ (Nat.lt_succ_self _)).trans hz'
  refine ⟨_,P.L.draw_mem (a.site.offset+1) t,t,?_⟩
  rw [R.child_eq (sub (Nat.le_succ _) hz ht)]
  have hd : P.all.draw a.site.offset t = P.L.draw (a.site.offset+1) t := by
    simp [Plan.all,Lot.draw,he]
  have heq : R.child (R.key x r n) t = (⟨a.add (P.L.draw (a.site.offset+1) t).1,
      P.len,(P.L.draw (a.site.offset+1) t).2⟩ : Site) := by
    change R.child a t = _
    unfold Rules.child
    rw [hd]
  rw [heq]
  exact ⟨rfl,rfl,ht'⟩

theorem same_answer (hs : IsCompact s) (hm : Sound F m) (hn : Late F m R n)
    (hr : ∀ t ∈ s, F.Reports (R.encode x t) m y)
    (h : Big s (15/16) (R.stage x r n).offset r)
    (h' : Big s (15/16) (R.stage x r (n+1)).offset r) :
    rounded F (endpoint (R.stage x r (n+1)).marks) m =
      rounded F (endpoint (R.stage x r n).marks) m := by
  let a := R.key x r n
  let P := R.plan a
  obtain ⟨d,hd,t,hl,he,ht⟩ := first_child hs h
  have h1 := basic_bits hs hm hn.succ hr ht
  rw [hl,he] at h1
  have h2 := mid_bits hs hm hn hr h
  have h3 : ∀ i < P.len, rounded F (endpoint (R.stage x r (n+1)).marks) m i = y i := by
    apply basic_bits hs hm hn.succ hr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num : (7/8:ℝ) ≤ 15/16)
      measureReal_nonneg) h'
  obtain ⟨_,hlow,_,hall⟩ := hn a le_rfl
  have h₀ : a.next d ∈ First a P.L :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd)
  have h₁ : a.next d ∈ P.all.options.image a.next :=
    Finset.mem_image_of_mem _ (Finset.mem_union_left _ hd)
  have h₂ : endpoint (R.stage x r (n+1)).marks ∈ P.all.options.image a.next :=
    Finset.mem_image_of_mem a.next (P.all.draw_mem a.site.offset r)
  have hl' : P.mid ≤ P.len := (R.grows a).2.1
  exact (hall _ h₂ _ h₁ (fun i hi => (h3 i hi).trans (h1 i hi).symm)).trans
    (hlow _ h₀ _ (Finset.mem_insert_self _ _)
      (fun i hi => (h1 i (hi.trans_le hl')).trans (h2 i hi).symm))

#print axioms same_answer
theorem compact_capture (hs : IsCompact s) (hp : coin s ≠ 0) (hm : Ready F R m)
    (hr : ∀ t ∈ s, F.Reports (R.encode x t) m y) :
    ∃ u, rounded F (endpoint u) m = y := by
  obtain ⟨hgood,N,hN⟩ := hm
  obtain ⟨z,k,hk⟩ := dense_branch hs.isClosed.measurableSet hp
    (by norm_num : (0:ℝ) < 15/16) (by norm_num)
  let M := max k N
  have hb : ∀ n ≥ M, Big s (15/16) (R.stage x z n).offset z :=
    fun n hn => hk _ (((le_max_left _ _).trans hn).trans (R.offset _ _ _).le)
  have hl : ∀ n ≥ M, Late F m R n :=
    fun _ hn a ha => hN a (((le_max_right _ _).trans hn).trans ha)
  have he : ∀ n ≥ M, rounded F (endpoint (R.stage x z n).marks) m =
      rounded F (endpoint (R.stage x z M).marks) m := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact (same_answer hs hgood (hl n hn) hr (hb n hn) (hb _ (by omega))).trans ih
  refine ⟨(R.stage x z M).marks,?_⟩
  ext i
  let n := max M (i+1)
  have hn : M ≤ n := le_max_left _ _
  have hi : i < (R.plan (R.key x z n)).mid :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
      (R.len x z n)) (R.grows (R.key x z n)).1
  rw [← he _ hn]
  exact mid_bits hs hgood (hl _ hn) hr (hb _ hn) i hi

theorem capture (hm : Ready F R m)
    (hp : coin {t | F.Reports (R.encode x t) m y} ≠ 0) :
    ∃ u, rounded F (endpoint u) m = y := by
  have hc : Continuous fun t => (R.encode x t,m) :=
    (R.encode_ct.comp (Continuous.prodMk_right x)).prodMk continuous_const
  have hu : MeasurableSet {t | F.Reports (R.encode x t) m y} := by
    unfold Forecast.Reports
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i => ((F.opens i (y i)).preimage hc).measurableSet
  have h := pos_iff_ne_zero.mpr hp
  rw [hu.measure_eq_iSup_isCompact coin] at h
  simp only [lt_iSup_iff] at h
  obtain ⟨s,hs,hc',hs'⟩ := h
  exact compact_capture hc' hs'.ne' hm fun t ht => hs ht

theorem sparse_predictions (F : Forecast μ) :
    ∃ (R : Rules) (L : ℕ → X → Tape), (∀ i, Measurable (L i)) ∧
      ∀ᵐ m ∂μ, ∀ x y, coin {t | F.Reports (R.encode x t) m y} ≠ 0 → ∃ i, L i m = y := by
  obtain ⟨R,hR⟩ := rules_exist F
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset ℕ)
  refine ⟨R,fun i => rounded F (endpoint (e i)),fun _ => rounded_meas _ _,?_⟩
  filter_upwards [hR] with m hm
  intro x y h
  obtain ⟨u,hu⟩ := capture hm h
  obtain ⟨i,rfl⟩ := he u
  exact ⟨i,hu⟩

#print axioms sparse_predictions

end Mixture

end Martin
end
