# Martin’s conjecture, Part I, for Borel functions

Start with **MartinBorel.lean**. Its theorem `Martin.martin_borel` states the result directly for binary sequences and mathlib’s Turing reducibility. For every Borel, Turing-invariant function f on Cantor space, at least one of the following holds.

1. There are reals b and y such that f(x) is Turing equivalent to y whenever x computes b.
2. There is a real b such that f(x) computes x whenever x computes b.

`bits x` is the total oracle that returns the natural number 0 or 1 at each input. Both sigma algebras in the statement are explicitly Borel. Invariance requires equality only of the output degrees for Turing-equivalent inputs. The constant alternative produces a real representative and the two alternatives may use different cone bases.

Theorem `Martin.borel_partI` in BorelPartI.lean is the degree formulation. Its proof and the direct statement use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound` according to `#print axioms`. All game and probability inputs to these results are proved in the dependency tree. This is a formalization in ordinary classical Lean with mathlib. It does not implement the syntax and proof calculus of ZFC inside Lean.

## Checking the Borel statement independently

ReferenceOracles.lean and ReferenceBorel.lean use mathlib alone. Read `Reference.BorelResult` there for a short statement with no local proof definitions. CheckBorel.lean imports those files and the proof. Its check `Reference.borel_checked` is just `Martin.martin_borel` at the reference type, without an intervening lemma. This tests the oracles, the directions of both reductions, the two Borel sigma algebras and the quantifiers on the cones.

## Proof guide

1. **Reduction to stability.** The local theorem in Local.lean examines the output on a join with a fair random real. Split.lean, Random.lean and the Borel games in Games.lean turn a failure of domination into stability. Above some base, adjoining a random real almost surely preserves the output degree.
2. **Random minima.** ML.lean, Van.lean and RefineOpen.lean prove the required properties of relative randomness, including a compact choice principle. LexMin.lean and Marks.lean select lexicographic minima in a countable well-order of bits. A mark over x must be random over x and be the minimum of a closed set coded below x. Freeze.lean holds a minimum fixed on a positive set of random parameters.
3. **Avoidance.** If the degree map is also nonconstant on every cone, the representatives of its output avoid every fixed tape on some cone. Exclusion.lean extends this to a fixed Borel reading of a marked matrix by induction on the order of the rows. The successor step removes atoms of the conditional distribution. The limit step uses order-preserving changes of rows, bounded distortion and two independent copies. Readings.lean shows that it suffices to find output representatives in a fixed countable family of Borel readings cofinally often.
4. **Decoding a Borel map.** Gates.lean and Decode.lean organize Borel tests in a countable well-order. At a random minimum, one of a fixed countable family of partial decoders reports all output bits. A single integer selects the decoder.
5. **Consistent predictions.** SampleDegree.lean uses random shifts in names for real parameters. For a stable map the sample outputs almost surely have the same degree. Equilibrium.lean constructs a family of predictions by applying the finite cubical fixed-point theorem and then compactness. Contents.lean and Scores.lean justify passage from clopen integrals to measurable densities. Presentation.lean obtains open reports with weakly continuous predictions on a continuous family of inputs.
6. **Sparse coding.** Weak.lean and Blend.lean convert weak continuity into small mean square error for a finite random choice of delayed markers. Markers.lean selects two groups of choices with different finite tests. Coding.lean proves that the encoded tape has exactly the degree of the two inputs joined, on a cone. Transfer.lean passes probability estimates back up the tree. Capture.lean proves that, for almost every mark simultaneously for all inputs, every answer with positive probability occurs among the rounded predictions at finite endpoints.
7. **Conclusion.** BorelPartI.lean holds a mark fixed on a positive set, uses stability and countability of degree classes to obtain a positive-probability answer, then invokes the countable-list theorem. MartinBorel.lean unfolds the resulting alternatives using only total binary oracles.

The distinction between a common exceptional set and exceptional sets that can vary with the input matters in step 6. The quantifiers can be checked in `Martin.Mixture.sparse_predictions`. The theorem `Martin.presented_list` applies that uniform conclusion to the frozen mark.


## Build and verification

Use Lean 4.21.0 with mathlib at `308445d7985027f538e281e18df29ca16ede2ba3`. The archive includes every project module, the needed sources for Borel determinacy and the cubical fixed-point theorem, and their licenses. It leaves the toolchain and mathlib to Lake. See NOTICE.md for source credits. On Windows, extracting to a short path can help with long file names.

### Fresh Lake project

With Elan installed, open a terminal at the extracted package root and run

```text
lake update
lake exe cache get
lake build
lake env lean CheckBorel.lean
```

The last line shows the reference statements and axiom checks. To print the original theorem types, also run the same command on `MartinBorel.lean`. The optional command `python verify.py --lake-replay` then runs the kernel check on the Lake build.

### Use an existing built mathlib checkout

Run `python verify.py PATH_TO_MATHLIB`, replacing the final argument with the path to mathlib itself. This requires Python 3, the pinned Lean version and the compiled mathlib dependencies. The script also checks the revision if the checkout has Git metadata. It recompiles every project module in dependency order into `.check` and then runs the kernel check. It does not change the mathlib checkout.

### What is checked

`tools/KernelCheck.lean` loads the compiled project modules as data and imports the external dependencies separately. It rejects project axioms in safe declarations and direct references to `sorryAx`, then invokes Lean’s own `Environment.replay`. This sends the safe declarations through the Lean kernel again, including comparison of the generated constructors and recursors. As in Lean’s replay API, unsafe and partial compiler entries are excluded. The script also runs the transitive axiom collector over all replayed declarations. It accepts only `propext`, `Classical.choice` and `Quot.sound`. This repeats the check with the same kernel implementation. It does not reprove mathlib or validate the interpretation of mathematical definitions. Explicit hypotheses are visible in a theorem’s type and remain hypotheses regardless of the printed axiom list.
