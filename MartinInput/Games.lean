-- Local namespace changed from SacksChecks to MartinArchiveChecks for coexistence.
import Degrees
import BorelDet.Proof.borel_determinacy

/-! # A functional form of Borel determinacy

In each round I plays a letter in A, then II plays a letter in B.
I's next move depends on strictly earlier letters of II, and II may use
I's current letter as well. We derive this form from Borel determinacy
on a pruned tree, using the full tree on the product alphabet.
-/
open MartinArchiveChecks MartinArchiveChecks.Effective MartinArchiveChecks.Effective.Oracle RandomJoin
open Set MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Martin

section
variable {A B : Type} {k : ℕ}

/-- Output at n depends only on input strictly below n + k. -/
def Causal (k : ℕ) (f : (ℕ → A) → ℕ → B) :=
  ∀ ⦃x y : ℕ → A⦄ (n : ℕ), (∀ i < n + k, x i = y i) → f x n = f y n

theorem Causal.continuous [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
    {f : (ℕ → A) → ℕ → B} (h : Causal k f) : Continuous f := by
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : ∀ᶠ y : ℕ → A in 𝓝 x, ∀ i ∈ Set.Iio (n+k), y i = x i := by
    apply (eventually_all_finite (finite_Iio _)).mpr
    intro i _
    have he : Tendsto (fun y : ℕ → A => y i) (𝓝 x) (𝓝 (x i)) :=
      (continuous_apply i).continuousAt
    rwa [nhds_discrete A,tendsto_pure] at he
  exact tendsto_const_nhds.congr' (ht.mono fun _ hy => (h n hy).symm)

def Decided (W : (ℕ → A) → (ℕ → B) → Prop) :=
  (∃ f, Causal 0 f ∧ ∀ y, W (f y) y) ∨ (∃ g, Causal 1 g ∧ ∀ x, ¬ W x (g x))

end

namespace Games
open GaleStewartGame Descriptive Tree Stream'.Discrete

variable {C : Type} {p : Player}

abbrev S (C : Type) (p : Player) := Strategy (⊤ : tree C) p

def nextMove (s : S C p) (t : ℕ → C) (l : List C) : C :=
  if h : IsPosition l p then (s ⟨l,by simp⟩ h).val else t (l.length / 2)

def history (s : S C p) (t : ℕ → C) : ℕ → List C
  | 0 => []
  | n+1 => history s t n ++ [nextMove s t (history s t n)]

def play (s : S C p) (t : ℕ → C) : Stream' C := fun n => nextMove s t (history s t n)

theorem history_eq_take (s : S C p) (t : ℕ → C) (n : ℕ) :
    Stream'.take n (play s t) = history s t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream'.take_succ',ih]; rfl

@[simp] theorem length_hist (s : S C p) (t : ℕ → C) (n : ℕ) :
    (history s t n).length = n := by rw [← history_eq_take,Stream'.length_take]

theorem compatible (s : S C p) (t : ℕ → C) :
    play s t ∈ body s.pre.subtree := by
  apply (strategy_body _).mpr
  refine ⟨fun _ _ => by simp,?_⟩
  rintro ⟨l,hl⟩ hp h
  have e : l = history s t l.length := ((principalOpen_iff_restrict _ _).mp h).trans (history_eq_take _ _ _)
  change nextMove s t (history s t l.length) = _
  rw [← e]
  exact dif_pos hp

theorem free_move (s : S C p) (t : ℕ → C) (n : ℕ) (h : n % 2 ≠ p.toNat) :
    (play s t).get n = t (n / 2) := by
  simp [play,Stream'.get,nextMove,IsPosition,h]

theorem history_congr (s : S C p) {t u : ℕ → C} (n : ℕ)
    (h : ∀ i < n, i % 2 ≠ p.toNat → t (i/2) = u (i/2)) :
    history s t n = history s u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history,history,ih (fun i hi => h i (by omega))]
    simp only [nextMove]
    split
    · rfl
    · rename_i h'
      simp only [IsPosition,length_hist] at h'
      rw [length_hist,h n (by omega) h']

theorem forced_move (s : S C p) {t u : ℕ → C} (n : ℕ) (hn : n % 2 = p.toNat)
    (h : ∀ i < n, i % 2 ≠ p.toNat → t (i/2) = u (i/2)) :
    (play s t).get n = (play s u).get n := by
  change nextMove s t _ = nextMove s u _
  rw [history_congr s n h]
  have hp : IsPosition (history s u n) p := by simpa only [IsPosition,length_hist] using hn
  simp only [nextMove,dif_pos hp]

variable {A B : Type}

def fstMoves (r : Stream' (A × B)) : ℕ → A := fun n => (r.get (2*n)).1
def sndMoves (r : Stream' (A × B)) : ℕ → B := fun n => (r.get (2*n+1)).2

def full (W : (ℕ → A) → (ℕ → B) → Prop) : Game (A × B) where
  tree := ⊤
  payoff := {r | W (fstMoves r.val) (sndMoves r.val)}

theorem toFunctional [Nonempty A] [Nonempty B] {W : (ℕ → A) → (ℕ → B) → Prop}
    (h : (full W).IsDetermined) : Decided W := by
  let a : A := Classical.arbitrary _
  let b : B := Classical.arbitrary _
  obtain ⟨p,s,hs⟩ := h
  cases p with
  | zero =>
    let t := fun y : ℕ → B => fun n => (a,y n)
    left
    refine ⟨fun y => fstMoves (play s (t y)),?_,?_⟩
    · intro x y n hn
      apply congrArg Prod.fst
      apply forced_move s (2*n) (by simp [Player.toNat])
      intro i hi _
      simp only [t,hn (i/2) (by omega)]
    · intro y
      have h : W (fstMoves (play s (t y))) (sndMoves (play s (t y))) := by
        obtain ⟨r,hr,e⟩ := hs (compatible s (t y))
        rw [← e]
        exact hr
      have he : sndMoves (play s (t y)) = y := by
        funext n
        rw [sndMoves,free_move s _ _ (by simp [Player.toNat]),
          show (2*n+1)/2 = n by omega]
      rwa [he] at h
  | one =>
    let t := fun x : ℕ → A => fun n => (x n,b)
    right
    refine ⟨fun x => sndMoves (play s (t x)),?_,?_⟩
    · intro x y n hn
      apply congrArg Prod.snd
      apply forced_move s (2*n+1) (by simp [Player.toNat])
      intro i hi _
      simp only [t,hn (i/2) (by omega)]
    · intro x
      have h : ¬ W (fstMoves (play s (t x))) (sndMoves (play s (t x))) := by
        obtain ⟨r,hr,e⟩ := hs (compatible s (t x))
        rw [← e]
        exact hr
      have he : fstMoves (play s (t x)) = x := by
        funext n
        rw [fstMoves,free_move s _ _ (by simp [Player.toNat]),
          show (2*n)/2 = n by omega]
      rwa [he] at h

theorem moves_continuous [TopologicalSpace A] [TopologicalSpace B] :
    Continuous (fun r : Stream' (A × B) => (fstMoves r,sndMoves r)) := by
  letI : TopologicalSpace (A × B) := ⊥
  letI : DiscreteTopology (A × B) := ⟨rfl⟩
  apply Continuous.prodMk
  · apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology (f := Prod.fst)).comp (continuous_apply (2*n))
  · apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology (f := Prod.snd)).comp (continuous_apply (2*n+1))

theorem borel [Nonempty A] [Nonempty B] [TopologicalSpace A] [TopologicalSpace B]
    {W : (ℕ → A) → (ℕ → B) → Prop}
    (h : MeasurableSet[borel ((ℕ → A) × (ℕ → B))] {p | W p.1 p.2}) : Decided W := by
  apply toFunctional
  apply borel_determinacy _ top_isPruned
  exact h.preimage (moves_continuous.comp continuous_subtype_val).borel_measurable

theorem measurable [Nonempty A] [Nonempty B] [TopologicalSpace A] [TopologicalSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    {W : (ℕ → A) → (ℕ → B) → Prop}
    (h : MeasurableSet {p : (ℕ → A) × (ℕ → B) | W p.1 p.2}) : Decided W := by
  apply borel
  rw [← BorelSpace.measurable_eq]
  exact h

end Games

/-- An invariant set with a determined membership game contains a cone
or its complement contains a cone. -/
theorem cone_decision {P : Tape → Prop} (hi : Invariant P)
    (hd : Decided (fun x y : Tape => P (weave x y))) :
    Cone P ∨ Cone (fun x => ¬ P x) := by
  rcases hd with ⟨f,hf,hw⟩ | ⟨g,hg,hw⟩
  · left
    apply (continuous_cone hf.continuous).mono
    intro x hx
    exact (hi (le_antisymm (merge hx le_rfl) (right (f x) x))).mp (hw x)
  · right
    apply (continuous_cone hg.continuous).mono
    intro x hx
    exact fun h => hw x ((hi (le_antisymm (merge le_rfl hx) (left x (g x)))).mpr h)

theorem borel_cone {P : Tape → Prop} (hi : Invariant P) (hm : MeasurableSet {x | P x}) :
    Cone P ∨ Cone (fun x => ¬ P x) :=
  cone_decision hi (Games.measurable (hm.preimage (weave_ct continuous_fst continuous_snd).measurable))

theorem cone_of_cofinal {P : Tape → Prop} (h : Cone P ∨ Cone (fun x => ¬ P x)) (hc : Cofinal P) :
    Cone P := by
  rcases h with h|⟨b,h⟩
  · exact h
  obtain ⟨x,hx,hp⟩ := hc b
  exact (h x hx hp).elim

theorem borel_cone_of_cofinal {P : Tape → Prop} (hi : Invariant P)
    (hm : MeasurableSet {x | P x}) (hc : Cofinal P) : Cone P :=
  cone_of_cofinal (borel_cone hi hm) hc

/-- On a cone, a nonconstant invariant Borel assignment of degrees avoids
any prescribed countable family of degrees. -/
theorem countable_avoid {F : Tape → TuringDegree} (h : ¬Constant F)
    {D : Set TuringDegree} (hc : D.Countable)
    (hd : ∀ d ∈ D, (Cone fun x => F x = d) ∨ Cone (fun x => F x ≠ d)) :
    Cone fun x => F x ∉ D := by
  letI := hc.to_subtype
  have he : ∀ d : D, Cone (fun x => F x ≠ d.val) :=
    fun d => (hd d d.property).resolve_left (fun he => h ⟨_, he⟩)
  exact (cone_all he).mono (fun x hx hd => hx ⟨_,hd⟩ rfl)

#print axioms borel_cone


end Martin
end
