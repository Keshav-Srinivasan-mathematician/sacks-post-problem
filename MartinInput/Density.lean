-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Random

/-! # A density argument for positive sets of fair tapes

The finite version below finds a cylinder where a specified set occupies
more than a chosen fraction. The heavier of the two children retains the
bound. If the fraction is at least one half both children meet the set.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

namespace Cyl

def cell (n : ℕ) (x : Tape) := {y : Tape | ∀ i < n, y i = x i}

theorem cell_open (n x) : IsOpen (cell n x) := by
  rw [show cell n x = Stream'.Discrete.principalOpen (Stream'.take n x) by
    ext y; exact (Stream'.Discrete.principalOpen_restrict n y x).symm]
  exact Stream'.Discrete.principalOpen_isOpen _

theorem cell_clopen (n x) : IsClopen (cell n x) := by
  refine ⟨?_,cell_open _ _⟩
  have e : cell n x = ⋂ i, ⋂ (_ : i < n), {y : Tape | y i = x i} := by
    ext y
    simp [cell]
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem mem (n x) : x ∈ cell n x := fun _ _ => rfl

theorem sub {n m : ℕ} {x y : Tape} (h : n ≤ m) (hy : y ∈ cell n x) :
    cell m y ⊆ cell n x :=
  fun _ hz i hi => (hz i (by omega)).trans (hy i hi)

theorem eq {n : ℕ} {x y : Tape} (h : y ∈ cell n x) :
    cell n y = cell n x :=
  Subset.antisymm (sub le_rfl h) (sub le_rfl (fun i hi => (h i hi).symm))

def flip (n : ℕ) := plus (RandomJoin.singleton n)

theorem flip_mem (n x) : flip n x ∈ cell n x := by
  intro i hi
  have hn : i ≠ n := ne_of_lt hi
  simp [flip,plus,RandomJoin.singleton,hn]

theorem flipped (n x) : flip n x n = !(x n) := by
  simp [flip,plus,RandomJoin.singleton]

theorem split_cell (n x) :
    cell n x = cell (n+1) x ∪ cell (n+1) (flip n x) := by
  refine Subset.antisymm ?_ (union_subset (sub (by omega) (mem n x)) (sub (by omega) (flip_mem _ _)))
  intro y hy
  by_cases he : y n = x n
  · left
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact hy i h
    · exact he
  · right
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact (hy i h).trans (flip_mem n x i h).symm
    · rw [flipped]
      cases h : y i <;> cases h' : x i <;> simp_all

theorem split_mass (s : Set Tape) (hs : MeasurableSet s) (n x) :
    coin.real (s ∩ cell n x) =
    coin.real (s ∩ cell (n+1) x) + coin.real (s ∩ cell (n+1) (flip n x)) := by
  rw [split_cell,inter_union_distrib_left]
  apply measureReal_union _ (hs.inter (cell_open _ _).measurableSet)
  rw [Set.disjoint_left]
  rintro y ⟨_,h⟩ ⟨_,h'⟩
  have e := (h n (by omega)).symm.trans (h' n (by omega))
  rw [flipped] at e
  simp at e

theorem split_total (n x) : coin.real (cell n x) =
    coin.real (cell (n+1) x) + coin.real (cell (n+1) (flip n x)) := by
  simpa using split_mass Set.univ MeasurableSet.univ n x

theorem equal_mass (n x) : coin.real (cell (n+1) x) = coin.real (cell (n+1) (flip n x)) := by
  have e : (flip n) ⁻¹' cell (n+1) (flip n x) = cell (n+1) x := by
    ext y
    simp [cell,flip,plus]
  calc
    _ = coin.real ((flip n) ⁻¹' cell (n+1) (flip n x)) := by rw [e]
    _ = _ := (pmp_plus _).measureReal_preimage (cell_open _ _).measurableSet.nullMeasurableSet

def Big (s : Set Tape) (t : ℝ) (n : ℕ) (x : Tape) :=
  t * coin.real (cell n x) < coin.real (s ∩ cell n x)

theorem descend {s : Set Tape} (hs : MeasurableSet s) {t n x} (h : Big s t n x) :
    ∃ y ∈ cell n x, Big s t (n+1) y := by
  by_cases h0 : Big s t (n+1) x
  · exact ⟨x,mem n x,h0⟩
  refine ⟨_,flip_mem n x,?_⟩
  unfold Big at *
  rw [split_mass _ hs,split_total,mul_add] at h
  linarith

theorem down {s : Set Tape} (hs : MeasurableSet s) {t n x} (h : Big s t n x) {m}
    (hm : n ≤ m) : ∃ y ∈ cell n x, Big s t m y := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨x,mem n x,h⟩
  | succ m hm ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    obtain ⟨z,hz,hz'⟩ := descend hs hy'
    exact ⟨z,sub hm hy hz,hz'⟩

theorem positive_iff {s : Set Tape} : 0 < coin.real s ↔ coin s ≠ 0 :=
  (lt_iff_le_and_ne.trans (and_iff_right measureReal_nonneg)).trans
    (ne_comm.trans (not_congr (measureReal_eq_zero_iff)))

theorem big_cell {s : Set Tape} (hs : MeasurableSet s) (hp : coin s ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    ∃ n ≥ k, ∃ x, Big s t n x := by
  have hpos := positive_iff.mpr hp
  let ε := (1 - t) * coin.real s / 4
  have he : 0 < ε := div_pos (mul_pos (sub_pos.mpr ht') hpos) (by norm_num)
  obtain ⟨C,hC,hδ⟩ := clopen_error (μ := coin) hs he
  obtain ⟨a,ha⟩ := Bits.finite_bits hC
  let n := max k (a.sup id + 1)
  use n,le_max_left _ _
  have hdf : coin.real (s \ C) ≤ ε :=
    (measureReal_mono (fun _ hx => Set.mem_symmDiff.mpr (Or.inl hx) : s \ C ⊆ symmDiff s C)).trans hδ
  have hdf' : coin.real (C \ s) ≤ ε :=
    (measureReal_mono (fun _ hx => Set.mem_symmDiff.mpr (Or.inr hx) : C \ s ⊆ symmDiff s C)).trans hδ
  have hsc := measureReal_inter_add_diff (μ := coin) (s := s) hC.isOpen.measurableSet
  have hcs := measureReal_inter_add_diff (μ := coin) (s := C) hs
  rw [inter_comm C] at hcs
  have hroot : t * coin.real C < coin.real (s ∩ C) := by
    unfold ε at *
    have hl : t * coin.real (C \ s) ≤ coin.real (C \ s) :=
      mul_le_of_le_one_left measureReal_nonneg ht'.le
    have hl' := mul_le_mul_of_nonneg_left (measureReal_nonneg (μ := coin) (s := s \ C)) ht.le
    nlinarith
  have hloc : ∀ m (x : Tape), t * coin.real (C ∩ cell m x) <
      coin.real ((s ∩ C) ∩ cell m x) → ∃ y, t * coin.real (C ∩ cell (m+1) y) <
      coin.real ((s ∩ C) ∩ cell (m+1) y) := by
    intro m x h
    rw [split_mass C hC.isOpen.measurableSet,split_mass _ (hs.inter hC.isOpen.measurableSet),mul_add] at h
    by_contra! h'
    exact (not_lt.mpr (add_le_add (h' x) (h' (flip m x)))) h
  have hex : ∀ m, ∃ x, t * coin.real (C ∩ cell m x) < coin.real ((s ∩ C) ∩ cell m x) := by
    intro m
    induction m with
    | zero =>
      use fun _ => false
      simpa [cell] using hroot
    | succ m ih => obtain ⟨x,hx⟩ := ih; exact hloc _ _ hx
  obtain ⟨x,hx⟩ := hex n
  have hne : ((s ∩ C) ∩ cell n x).Nonempty := by
    by_contra! h0
    rw [h0,measureReal_empty] at hx
    exact (not_lt.mpr (mul_nonneg ht.le measureReal_nonneg)) hx
  obtain ⟨v,⟨_,hv⟩,hv'⟩ := hne
  have hin : cell n x ⊆ C := by
    intro y hy
    refine ha v y (fun i hi => ?_) hv
    have hi' : i < n := lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _)
    exact (hv' i hi').trans (hy i hi').symm
  rw [inter_eq_self_of_subset_right hin,inter_assoc,inter_eq_self_of_subset_right hin] at hx
  exact ⟨x,hx⟩

theorem both_meet {s : Set Tape} (hs : MeasurableSet s) {n x}
    (h : Big s (1/2) n x) :
    (s ∩ cell (n+1) x).Nonempty ∧ (s ∩ cell (n+1) (flip n x)).Nonempty := by
  have h1 := measureReal_mono (μ := coin) (inter_subset_right (s := s) (t := cell (n+1) x))
  have h2 := measureReal_mono (μ := coin) (inter_subset_right (s := s) (t := cell (n+1) (flip n x)))
  have he := equal_mass n x
  rw [Big,split_mass s hs,split_total] at h
  constructor
  · by_contra! h'
    rw [h',measureReal_empty] at h
    linarith
  · by_contra! h'
    rw [h',measureReal_empty] at h
    linarith

theorem big_closed (s : Set Tape) (t : ℝ) (n : ℕ) :
    IsClosed {x | Big s t n x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine mem_of_superset ((cell_open n x).mem_nhds (mem n x)) ?_
  intro y hy
  change ¬Big s t n y
  simpa only [Big,eq hy] using (show ¬Big s t n x from hx)

/-- An infinite branch all of whose late cylinders have large relative mass. -/
theorem dense_branch {s : Set Tape} (hs : MeasurableSet s) (hp : coin s ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ x, ∃ k, ∀ n ≥ k, Big s t n x := by
  obtain ⟨k,_,x,hx⟩ := big_cell hs hp ht ht' 0
  let V := fun m : ℕ => {y | ∀ n, k ≤ n → n ≤ m → Big s t n y}
  have hV : ∀ m, IsClosed (V m) := by
    intro m
    simp only [V,setOf_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ => big_closed _ _ _
  have hne : ∀ m, (V m).Nonempty := by
    intro m
    induction m with
    | zero =>
      refine ⟨x,fun n hn hm => ?_⟩
      rwa [show n = k by omega]
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      by_cases h : k ≤ m
      · obtain ⟨z,hz,hz'⟩ := descend hs (hy m h le_rfl)
        refine ⟨z,fun n hn hm => ?_⟩
        rcases lt_or_eq_of_le hm with h'|rfl
        · have hzy : z ∈ cell n y := fun i hi => hz i (by omega)
          simpa only [Big,eq hzy] using hy n hn (by omega)
        · exact hz'
      · exact ⟨x,fun n hn hm => by rwa [show n = k by omega]⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
    (fun m _ hy n hn hm => hy n hn (hm.trans (by omega))) hne (hV 0).isCompact hV
  exact ⟨z,k,fun n hn => mem_iInter.mp hz n n hn le_rfl⟩

theorem split_path {s : Set Tape} (hs : IsClosed s) (hp : coin s ≠ 0) :
    ∃ x ∈ s, ∃ k, ∀ n ≥ k, ∃ y ∈ s, y ∈ cell n x ∧ y n ≠ x n := by
  obtain ⟨x,k,h⟩ := dense_branch hs.measurableSet hp
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨x,?_,k,?_⟩
  · by_contra hn
    obtain ⟨n,hn',hc⟩ := (Stream'.Discrete.hasBasis_principalOpen' k x).mem_iff.mp
      (hs.isOpen_compl.mem_nhds hn)
    obtain ⟨y,hy,h'⟩ := (both_meet hs.measurableSet (h n hn')).1
    exact hc ((Stream'.Discrete.principalOpen_restrict n y x).mpr fun i hi => h' i (by omega)) hy
  · intro n hn
    obtain ⟨y,hy,h'⟩ := (both_meet hs.measurableSet (h n hn)).2
    refine ⟨y,hy,sub (Nat.le_succ n) (flip_mem n x) h',?_⟩
    rw [h' n (by omega),flipped]
    simp

end Cyl

end Martin
end
