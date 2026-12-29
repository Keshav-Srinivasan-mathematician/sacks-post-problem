-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Density

/-! # Coding by the positions of isolated bits

For two tapes x and r we mark one location in each row of a third tape.
Its residue mod 4 records x(n) and r(n). The delay before a marker is
free to depend on all earlier choices. Decoding uses a fixed search and
needs no code for the delays. The coding map is continuous.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
namespace Sparse
open Cyl

def col (b c : Bool) (d : ℕ) := 4*d + 2*b.toNat + c.toNat

theorem col_unique {b c b' c' d d'} (h : col b c d = col b' c' d') :
    b = b' ∧ c = c' := by
  cases b <;> cases b' <;> cases c <;> cases c' <;> simp [col] at h ⊢ <;> omega

@[fun_prop] theorem col_pr {A : Type} [Primcodable A] {b c : A → Bool} {d : A → ℕ}
    (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec fun i => col (b i) (c i) (d i) := by
  have h1 := (Primrec.dom_bool Bool.toNat).comp hb
  have h2 := (Primrec.dom_bool Bool.toNat).comp hc
  unfold col
  fun_prop

/-- On a well formed tape both payloads can be retrieved. -/
theorem decode {z x r : Tape} (d : ℕ → ℕ)
    (h : ∀ n t, z (Nat.pair n t) = true ↔ col (x n) (r n) (d n) = t) :
    degree (weave x r) ≤ degree z := by
  apply merge
  · apply le_iff.mpr
    let t := fun p : Atom × (Bool × ℕ) =>
      lit (Nat.pair p.1.1 (col p.1.2 p.2.1 p.2.2),true)
    refine reduction_of_search ((pos_test (u := t) (by unfold t; fun_prop)).ex) ?_
    intro n b
    simp only [t,yes_lit,given,Option.some.injEq,h]
    constructor
    · exact fun ⟨_,he⟩ => (col_unique he).1
    · rintro rfl; exact ⟨(r n,d n),rfl⟩
  · apply le_iff.mpr
    let t := fun p : Atom × (Bool × ℕ) =>
      lit (Nat.pair p.1.1 (col p.2.1 p.1.2 p.2.2),true)
    refine reduction_of_search ((pos_test (u := t) (by unfold t; fun_prop)).ex) ?_
    intro n b
    simp only [t,yes_lit,given,Option.some.injEq,h]
    constructor
    · exact fun ⟨_,he⟩ => (col_unique he).2
    · rintro rfl; exact ⟨(x n,d n),rfl⟩

/-- Add a marker without changing the rest of the tape. -/
def put (n : ℕ) (p : Tape) (b c : Bool) (d : ℕ) : Tape :=
  fun i => if i = Nat.pair n (col b c d) then true else p i

theorem put_near (n p b c d) : put n p b c d ∈ cell d p := by
  intro i hi
  have h : i < Nat.pair n (col b c d) :=
    lt_of_lt_of_le (show i < col b c d by unfold col; omega) (Nat.right_le_pair _ _)
  exact if_neg (ne_of_lt h)

theorem put_lim (n p b c) : Tendsto (put n p b c) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with d hd
  exact (put_near n p b c d i hd).symm

/-- A binary tree of delay and prefix-length choices. -/
structure Rule where
  delay : ℕ → Tape → ℕ → Bool → Bool → ℕ
  keep : ℕ → Tape → ℕ → Bool → Bool → ℕ
  late : ∀ n p k b c, k ≤ delay n p k b c
  nested : ∀ n p k b c, k ≤ keep n p k b c

namespace Rule
variable (R : Rule)

def stage (x r : Tape) : ℕ → Tape × ℕ
  | 0 => (fun _ => false,0)
  | n+1 =>
    let s := stage x r n
    (put n s.1 (x n) (r n) (R.delay n s.1 s.2 (x n) (r n)),
     R.keep n s.1 s.2 (x n) (r n))

def waitAt (x r n) :=
  R.delay n (R.stage x r n).1 (R.stage x r n).2 (x n) (r n)

def encode (x r : Tape) : Tape :=
  fun i => let n := i.unpair.1
           decide (col (x n) (r n) (R.waitAt x r n) = i.unpair.2)

theorem encode_pair (x r n t) : R.encode x r (Nat.pair n t) = true ↔
    col (x n) (r n) (R.waitAt x r n) = t := by simp [encode]

theorem recover (x r) : degree (weave x r) ≤ degree (R.encode x r) :=
  decode (R.waitAt x r) (R.encode_pair x r)

theorem stage_agree {x r y s : Tape} {n : ℕ}
    (hx : y ∈ cell n x) (hr : s ∈ cell n r) : R.stage y s n = R.stage x r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stage,stage,ih (fun i hi => hx i (by omega)) (fun i hi => hr i (by omega)),
      hx n (by omega),hr n (by omega)]

theorem encode_ct : Continuous fun z : Tape => R.encode (even z) (odd z) := by
  have h : Causal 1 (fun z : ℕ → Bool × Bool =>
      R.encode (fun n => (z n).1) (fun n => (z n).2)) := by
    intro x y i hi
    have hn : i.unpair.1 < i + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le _)
    have he := R.stage_agree (n := i.unpair.1)
      (y := fun n => (x n).1) (x := fun n => (y n).1)
      (s := fun n => (x n).2) (r := fun n => (y n).2)
      (fun n h => congrArg Prod.fst (hi n (by omega)))
      (fun n h => congrArg Prod.snd (hi n (by omega)))
    simp only [encode,waitAt,he,hi i.unpair.1 hn]
  have hp : Continuous (fun z : Tape => fun n => (even z n,odd z n)) :=
    continuous_pi fun n => ((continuous_apply n).comp even_ct).prodMk
      ((continuous_apply n).comp odd_ct)
  exact h.continuous.comp hp

theorem encode_ct_at (x : Tape) : Continuous (R.encode x) := by
  have he := R.encode_ct.comp (weave_ct (continuous_const (y := x)) continuous_id)
  simpa [Function.comp_def] using he

theorem encode_degree : Cone fun x => ∀ r, degree (R.encode x r) = degree (weave x r) := by
  obtain ⟨a,ha⟩ := continuous_cone R.encode_ct
  refine ⟨a,fun x hx r => le_antisymm ?_ (R.recover _ _)⟩
  simpa using ha _ (hx.trans (left x r))

theorem stage_bit (x r m i j) :
    (R.stage x r m).1 (Nat.pair i j) =
    if i < m then R.encode x r (Nat.pair i j) else false := by
  induction m with
  | zero => simp [stage]
  | succ m ih =>
    rw [stage]
    change put m _ _ _ (R.waitAt x r m) _ = _
    by_cases h : i = m
    · subst i
      simp [put,ih,encode,Nat.pair_eq_pair,eq_comm]
    · have he : Nat.pair i j ≠ Nat.pair m (col (x m) (r m) (R.waitAt x r m)) := by
        intro e
        have hx := congrArg (fun i : ℕ => i.unpair.1) e
        simp at hx
        exact h hx
      rw [put,if_neg he,ih]
      simp only [show i < m + 1 ↔ i < m by omega]

theorem tends (x r) : Tendsto (fun n => (R.stage x r n).1) atTop (𝓝 (R.encode x r)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i.unpair.1] with m hm
  simpa [hm] using (R.stage_bit x r m i.unpair.1 i.unpair.2).symm

theorem keep_le (x r) : Monotone fun n => (R.stage x r n).2 := by
  apply monotone_nat_of_le_succ
  intro n
  exact R.nested _ _ _ _ _

theorem kept (x r n) : R.encode x r ∈ cell (R.stage x r n).2 (R.stage x r n).1 := by
  apply (cell_clopen _ _).isClosed.mem_of_tendsto (R.tends x r)
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact mem _ _
  | succ m hm ih =>
    apply sub (R.keep_le x r hm) ih
    intro i hi
    exact put_near m _ (x m) (r m) (R.waitAt x r m) i
      (lt_of_lt_of_le hi (R.late _ _ _ _ _))

def endpoints : Set Tape := {y | ∃ x r n, (R.stage x r n).1 = y}

theorem countable_endpoints : R.endpoints.Countable := by
  let E := fun (n : ℕ) (p : List Bool × List Bool) =>
    (R.stage (p.1 ++ₛ (fun _ => false)) (p.2 ++ₛ (fun _ => false)) n).1
  refine (Set.countable_iUnion (fun i => countable_range (E i))).mono ?_
  rintro _ ⟨x,r,n,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨n,(Stream'.take n x,Stream'.take n r),?_⟩
  have ht : ∀ z : Tape, (Stream'.take n z ++ₛ (fun _ => false)) ∈ cell n z :=
    fun z => (Stream'.Discrete.principalOpen_restrict n _ _).mp
      (Stream'.Discrete.principalOpen_append_nil _ _)
  exact congrArg Prod.fst (R.stage_agree (ht x) (ht r))

end Rule
section Separation
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : Tape → Y}

theorem insulated (hf : Continuous f) {p q : Tape} (he : f p ≠ f q) (k : ℕ) :
    ∃ l ≥ k, ∀ v ∈ cell l p, ∀ w ∈ cell l q, f v ≠ f w := by
  obtain ⟨U,V,hU,hV,hp,hq,hd⟩ := t2_separation he
  obtain ⟨m,hm,h1⟩ := (Stream'.Discrete.hasBasis_principalOpen' k p).mem_iff.mp
    ((hU.preimage hf).mem_nhds hp)
  obtain ⟨n,_,h2⟩ := (Stream'.Discrete.hasBasis_principalOpen' k q).mem_iff.mp
    ((hV.preimage hf).mem_nhds hq)
  refine ⟨max m n,le_trans hm (le_max_left _ _),?_⟩
  intro v hv w hw h
  have hv' : f v ∈ U := h1 ((Stream'.Discrete.principalOpen_restrict m v p).mpr
    (fun i hi => hv i (hi.trans_le (le_max_left m n))))
  have hw' : f w ∈ V := h2 ((Stream'.Discrete.principalOpen_restrict n w q).mpr
    (fun i hi => hw i (hi.trans_le (le_max_right m n))))
  exact Set.disjoint_left.mp hd hv' (h.symm ▸ hw')

/-- If all sufficiently delayed cross-pairs agree, both displayed answers
must be the limiting answer. Otherwise protect two different answers. -/
theorem branch_choice (hf : Continuous f) (n p k b) :
    ∃ (d : Bool → ℕ) (l : ℕ), (∀ c, k ≤ d c) ∧ k ≤ l ∧
      let u := fun c => put n p b c (d c)
      (∀ c, f (u c) = f p) ∨
        ∀ v ∈ cell l (u false), ∀ w ∈ cell l (u true), f v ≠ f w := by
  by_cases h : ∃ i ≥ k, ∃ j ≥ k, f (put n p b false i) ≠ f (put n p b true j)
  · obtain ⟨i,hi,j,hj,hij⟩ := h
    obtain ⟨l,hl,hs⟩ := insulated hf hij k
    exact ⟨fun c => if c then j else i,l,by rintro (_|_) <;> assumption,hl,Or.inr hs⟩
  · push_neg at h
    have he : f (put n p b false k) = f p := by
      have hlim := (hf.tendsto p).comp (put_lim n p b true)
      have ht : Tendsto (f ∘ put n p b true) atTop (𝓝 (f (put n p b false k))) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with j hj
        exact h k le_rfl j hj
      exact tendsto_nhds_unique ht hlim
    refine ⟨fun _ => k,k,fun _ => le_rfl,le_rfl,Or.inl ?_⟩
    rintro (_|_)
    · exact he
    · exact (h k le_rfl k le_rfl).symm.trans he

def Separates (R : Rule) (f : Tape → Y) :=
  ∀ n p k b,
    let u := fun c => put n p b c (R.delay n p k b c)
    let D := fun c => cell (R.keep n p k b c) (u c)
    (∀ c, f (u c) = f p) ∨ ∀ v ∈ D false, ∀ w ∈ D true, f v ≠ f w

theorem separating_rule (hf : Continuous f) : ∃ R : Rule, Separates R f := by
  choose d l hd hl hh using branch_choice hf
  exact ⟨⟨d,fun n p k b _ => l n p k b,hd,fun n p k b _ => hl n p k b⟩,hh⟩

omit [TopologicalSpace Y] [T2Space Y] in
theorem same_stage {R : Rule} (hs : Separates R f)
    {x r s : Tape} {n} (ha : s ∈ cell n r) (hne : s n ≠ r n)
    (he : f (R.encode x r) = f (R.encode x s)) :
    f (R.stage x r (n+1)).1 = f (R.stage x r n).1 := by
  let p := (R.stage x r n).1
  let k := (R.stage x r n).2
  let u := fun c => put n p (x n) c (R.delay n p k (x n) c)
  let D := fun c => cell (R.keep n p k (x n) c) (u c)
  have hr : R.encode x r ∈ D (r n) := R.kept x r (n+1)
  have ht : R.encode x s ∈ D (s n) := by
    have h := R.kept x s (n+1)
    rw [Rule.stage,R.stage_agree (mem n x) ha] at h
    exact h
  rcases hs n p k (x n) with h|h
  · exact h _
  · exfalso
    cases er : r n <;> cases es : s n
    · exact hne (es.trans er.symm)
    · rw [er] at hr
      rw [es] at ht
      exact h _ hr _ ht he
    · rw [er] at hr
      rw [es] at ht
      exact h _ ht _ hr he.symm
    · exact hne (es.trans er.symm)

theorem atom_is_endpoint {R : Rule} (hs : Separates R f) (hf : Continuous f)
    (x : Tape) (y : Y) (hy : coin {r | f (R.encode x r) = y} ≠ 0) :
    y ∈ f '' R.endpoints := by
  have hc : IsClosed {r | f (R.encode x r) = y} :=
    isClosed_eq (hf.comp (R.encode_ct_at x)) continuous_const
  obtain ⟨r,hr,k,hk⟩ := split_path hc hy
  have he : ∀ n ≥ k, f (R.stage x r n).1 = f (R.stage x r k).1 := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      obtain ⟨s,hs',ha,hne⟩ := hk n hn
      exact (same_stage hs ha hne (Eq.trans hr (Eq.symm hs'))).trans ih
  have hlim := (hf.tendsto _).comp (R.tends x r)
  have ht : Tendsto (fun n => f (R.stage x r n).1) atTop (𝓝 (f (R.stage x r k).1)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun _ hn => (he _ hn).symm)
  exact ⟨_,⟨x,r,k,rfl⟩,(tendsto_nhds_unique ht hlim).trans hr⟩

/-- A single continuous, degree-preserving code works at every high base,
and all atoms of its conditional output laws lie in one countable list. -/
theorem sparse_coding (hf : Continuous f) :
    ∃ (R : Rule) (D : Set Y), D.Countable ∧
      ∀ (x : Tape) (y : Y), coin {r | f (R.encode x r) = y} ≠ 0 → y ∈ D := by
  obtain ⟨R,hR⟩ := separating_rule hf
  exact ⟨R,f '' R.endpoints,R.countable_endpoints.image _,atom_is_endpoint hR hf⟩
end Separation

end Sparse

end Martin
end
