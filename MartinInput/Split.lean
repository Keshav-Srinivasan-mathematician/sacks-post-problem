-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Games
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# A game for maps preserving cones

I supplies the next bit of y and any finite word. II chooses one bit of x.
The finite word and then that bit are appended to z. I must achieve both
x ≤ y and R z y. A fixed generic z permits continuous play of an arbitrary y
against any given strategy for II. In the other direction, against a fixed
strategy for I, z determines x. Both continuous operations have real codes.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin
namespace Split

open Stream'.Discrete

abbrev Move := Bool × ℕ
abbrev Moves := ℕ → Move

def bits (a : Moves) : Tape := fun i => (a i).1
def pad (m : Move) := parse (List Bool) m.2

def word (a : Moves) (x : Tape) : ℕ → List Bool
  | 0 => []
  | n+1 => word a x n ++ pad (a n) ++ [x n]

theorem long (a x n) : n ≤ (word a x n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => simp only [word,List.length_append,List.length_cons,List.length_nil]; omega

theorem grows (a x) {m n} (h : m ≤ n) : word a x m <+: word a x n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => rw [word]; exact ih.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

def out (a : Moves) (x : Tape) : Tape := fun i => (word a x (i+1))[i]'(long a x (i+1))

theorem extends_word (a x n) : out a x ∈ principalOpen (word a x n) := by
  apply (principalOpen_index _ _).mpr
  intro i hi
  change (word a x (i+1))[i]'(long a x (i+1)) = _
  rcases le_total (i+1) n with h|h
  · exact (grows a x h).getElem _
  · exact ((grows a x h).getElem hi).symm

theorem unique_out {a x z} (h : ∀ n, z ∈ principalOpen (word a x n)) : out a x = z := by
  funext i
  exact ((principalOpen_index _ _).mp (h (i+1)) i (long a x (i+1))).symm

theorem word_agree {a b : Moves} {x y : Tape} {n}
    (ha : ∀ i < n, a i = b i) (hx : ∀ i < n, x i = y i) : word a x n = word b y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ha n (by omega),hx n (by omega),
      ih (fun i hi => ha i (by omega)) (fun i hi => hx i (by omega))]

theorem bits_ct : Continuous bits :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)

theorem out_ct : Continuous (fun p : Moves × Tape => out p.1 p.2) := by
  let f := fun v : ℕ → Move × Bool => out (fun i => (v i).1) (fun i => (v i).2)
  have h : Causal 1 f := by
    intro x y i h
    have e := word_agree (a := fun j => (x j).1) (b := fun j => (y j).1)
      (x := fun j => (x j).2) (y := fun j => (y j).2) (n := i+1)
      (fun j hj => congrArg Prod.fst (h j hj)) (fun j hj => congrArg Prod.snd (h j hj))
    simp only [f,out,e]
  have hc : Continuous (fun p : Moves × Tape => fun i => (p.1 i,p.2 i)) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)
  exact h.continuous.comp hc

theorem inj {f : Tape → Moves} (hf : Causal 0 f) :
    Function.Injective (fun x => out (f x) x) := by
  intro x y he
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ew : word (f x) x n = word (f y) y n :=
      word_agree (fun i hi => hf i (fun j hj => ih j (by omega))) ih
    have ha : f x n = f y n := hf n ih
    have hx := extends_word (f x) x (n+1)
    have hy := extends_word (f y) y (n+1)
    change out (f x) x = out (f y) y at he
    rw [word,he,ew,ha,principalOpen_concat] at hx
    rw [word,principalOpen_concat] at hy
    exact hx.2.symm.trans hy.2

def reply (g : Moves → Tape) (l : List Move) (m : Move) : Bool :=
  g ((l ++ [m]) ++ₛ (fun _ => (false,0))) l.length

theorem reply_eq {g : Moves → Tape} (hg : Causal 1 g) (a : Moves) (n : ℕ) :
    reply g (Stream'.take n a) (a n) = g a n := by
  unfold reply
  rw [Stream'.length_take]
  apply hg
  intro i hi
  have h : i < (Stream'.take n a ++ [a n]).length := by simp; omega
  rw [show Stream'.take n a ++ [a n] = Stream'.take (n+1) a from Stream'.take_succ' n |>.symm]
  exact (Stream'.get_append_left _ _ _ (by simpa using hi)).trans (Stream'.take_get _ _ _ _)

abbrev Req := List Move × List Bool × Bool

/-- At any compatible position the possible next words are dense. -/
def meets (g : Moves → Tape) (q : Req) : Set Tape :=
  (principalOpen q.2.1)ᶜ ∪
  ⋃ n : ℕ, principalOpen (q.2.1 ++ pad (q.2.2,n) ++ [reply g q.1 (q.2.2,n)])

theorem open_meets (g q) : IsOpen (meets g q) := by
  apply IsOpen.union
  · rw [principalOpen_complement]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => principalOpen_isOpen _
  · exact isOpen_iUnion fun _ => principalOpen_isOpen _

theorem dense_meets (g q) : Dense (meets g q) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  by_cases h : x ∈ principalOpen q.2.1
  · obtain ⟨m,hm,hu⟩ := (hasBasis_principalOpen' q.2.1.length x).mem_iff.mp (ho.mem_nhds hx)
    obtain ⟨r,hr⟩ := (Stream'.take_prefix q.2.1.length m x).mpr hm
    have he := (principalOpen_iff_restrict _ _).mp h
    have e : Stream'.take m x = q.2.1 ++ r := by rw [← hr,← he]
    let n := Encodable.encode r
    let p := q.2.1 ++ pad (q.2.2,n)
    let b := reply g q.1 (q.2.2,n)
    let z : Tape := (p ++ [b]) ++ₛ x
    have hz : z ∈ principalOpen (p ++ [b]) := principalOpen_append_nil _ _
    refine ⟨z,hu ?_,Or.inr (mem_iUnion.mpr ⟨n,hz⟩)⟩
    rw [e]
    have hp : p = q.2.1 ++ r := by simp [p,pad,n]
    rw [← hp]
    exact principalOpen_sub _ _ hz
  · exact ⟨x,hx,Or.inl h⟩

theorem choose_pad (g : Moves → Tape) :
    ∃ (z : Tape) (d : Req → ℕ), ∀ l p b, z ∈ principalOpen p →
      let m := (b,d (l,p,b))
      z ∈ principalOpen (p ++ pad m ++ [reply g l m]) := by
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen (open_meets g) (dense_meets g)).nonempty
  have h : ∀ q : Req, ∃ n : ℕ, z ∈ principalOpen q.2.1 →
      z ∈ principalOpen (q.2.1 ++ pad (q.2.2,n) ++ [reply g q.1 (q.2.2,n)]) := by
    intro q
    rcases mem_iInter.mp hz q with hn|h
    · exact ⟨0,fun h => (hn h).elim⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨n,fun _ => hn⟩
  choose d hd using h
  exact ⟨z,d,fun l p b => hd (l,p,b)⟩

abbrev Position := List Move × List Bool

def proposal (d : Req → ℕ) (s : Position) (b : Bool) : Move := (b,d (s.1,s.2,b))

def state (g : Moves → Tape) (d : Req → ℕ) (y : Tape) : ℕ → Position
  | 0 => ([],[])
  | n+1 =>
    let s := state g d y n
    let m := proposal d s (y n)
    (s.1 ++ [m], s.2 ++ pad m ++ [reply g s.1 m])

def run (g : Moves → Tape) (d : Req → ℕ) (y : Tape) : Moves :=
  fun n => proposal d (state g d y n) (y n)

theorem run_causal (g d) : Causal 1 (run g d) := by
  have he : ∀ x y n, (∀ i < n, x i = y i) → state g d x n = state g d y n := by
    intro x y n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [state,state,ih (fun i hi => h i (by omega)),h n (by omega)]
  intro x y n hn
  rw [run,run,he x y n (fun i hi => hn i (by omega)),hn n (by omega)]

theorem state_spec {g} (hg : Causal 1 g) (d y n) :
    state g d y n = (Stream'.take n (run g d y), word (run g d y) (g (run g d y)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,Stream'.take_succ',word]
    change ((state g d y n).1 ++ [run g d y n],
      (state g d y n).2 ++ pad (run g d y n) ++ [reply g (state g d y n).1 (run g d y n)]) = _
    rw [ih]
    simp only [Stream'.get,reply_eq hg]

theorem run_spec {g} (hg : Causal 1 g) :
    ∃ (z : Tape) (a : Tape → Moves), Continuous a ∧ ∀ y,
      bits (a y) = y ∧ out (a y) (g (a y)) = z := by
  obtain ⟨z,d,hd⟩ := choose_pad g
  refine ⟨z,run g d,(run_causal _ _).continuous,fun y => ⟨rfl,?_⟩⟩
  apply unique_out
  intro n
  rw [← show (state g d y n).2 = word (run g d y) (g (run g d y)) n from congrArg Prod.snd (state_spec hg d y n)]
  induction n with
  | zero => exact (show z ∈ principalOpen ([] : List Bool) by simp)
  | succ n ih => exact hd _ _ (y n) ih

def payoff (R : Tape → Tape → Prop) (a : Moves) (x : Tape) :=
  degree x ≤ degree (bits a) ∧ R (out a x) (bits a)

theorem borel_payoff {R : Tape → Tape → Prop}
    (hm : MeasurableSet {p : Tape × Tape | R p.1 p.2}) : Decided (payoff R) := by
  apply Games.measurable
  have hb : Continuous (fun p : Moves × Tape => bits p.1) := bits_ct.comp continuous_fst
  exact (le_meas measurable_snd hb.measurable).inter (hm.preimage (out_ct.prodMk hb).measurable)

/-- The second player cannot win when all vertical sections contain cones. -/
theorem first_wins {R : Tape → Tape → Prop}
    (hs : ∀ z, Cone (R z)) (hd : Decided (payoff R)) :
    ∃ f, Causal 0 f ∧ ∀ x, payoff R (f x) x := by
  apply hd.resolve_right
  rintro ⟨g,hg,hw⟩
  obtain ⟨z,a,ha,h⟩ := run_spec hg
  obtain ⟨y,hy,hz⟩ := ((continuous_cone (hg.continuous.comp ha)).and (hs z)).exists
  apply hw (a y)
  rw [payoff,(h y).1,(h y).2]
  exact ⟨hy,hz⟩

end Split

/-- Only degrees of total characteristic-function oracles are intended.
Mathlib also allows partial-function oracles in its larger type. -/
def Realized (F : Tape → TuringDegree) := ∀ x, ∃ z, F x = degree z

theorem preserves_dominates {F : Tape → TuringDegree} (hr : Realized F)
    (hi : Invariant F) (hp : Preserves F)
    (hd : Decided (Split.payoff (fun z y => degree z ≤ F y))) : Dominates F := by
  obtain ⟨f,hf,hw⟩ := Split.first_wins hp hd
  have hc := Split.out_ct.comp (hf.continuous.prodMk continuous_id)
  obtain ⟨a,ha⟩ := inverse_code hc (Split.inj hf)
  apply ((continuous_cone (Split.bits_ct.comp hf.continuous)).and (hp a)).mono
  rintro x ⟨hx,ha'⟩
  have e : degree x = degree (Split.bits (f x)) := le_antisymm (hw x).1 hx
  have hout : degree (Split.out (f x) x) ≤ F x := (hi e).symm ▸ (hw x).2
  exact (ha x).trans (merge_le (hr x) ha' hout)

def Output (f : Tape → Tape) (x : Tape) := degree (f x)

theorem output_realized (f) : Realized (Output f) := fun x => ⟨f x,rfl⟩

theorem borel_preserves_dominates {f : Tape → Tape} (hm : Measurable f)
    (hi : Invariant (Output f)) (hp : Preserves (Output f)) : Dominates (Output f) :=
  preserves_dominates (output_realized f) hi hp
    (Split.borel_payoff (le_meas measurable_fst (hm.comp measurable_snd)))

theorem missing_on_cone {F : Tape → TuringDegree}
    (h : ¬Preserves F)
    (hd : ∀ a, (Cone fun x => degree a ≤ F x) ∨ Cone fun x => ¬ degree a ≤ F x) :
    ∃ a, Cone fun x => ¬ degree a ≤ F x := by
  obtain ⟨a,ha⟩ := not_forall.mp h
  exact ⟨a,(hd a).resolve_left ha⟩

theorem borel_missing {f : Tape → Tape} (hm : Measurable f) (hi : Invariant (Output f))
    (h : ¬Dominates (Output f)) : ∃ a, Cone fun x => ¬ degree a ≤ Output f x := by
  apply missing_on_cone (mt (borel_preserves_dominates hm hi) h)
  intro a
  exact borel_cone (fun _ _ e => by rw [hi e]) (le_meas measurable_const hm)

#print axioms preserves_dominates
#print axioms borel_preserves_dominates


end Martin
end
