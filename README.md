# There is no natural incomplete c.e. degree

**Keshav Srinivasan** · Lean 4.21.0 · mathlib v4.21.0

There is no natural incomplete c.e. degree. In 1966 Gerald Sacks asked whether one c.e. operator could solve Post’s problem relative to every oracle while preserving Turing equivalence. The answer is negative. Four fixed computable permutations of the natural numbers suffice to witness failure of degree invariance.

Sections 1.1 and 1.2 of the paper trace the history from Post’s program through Kleene–Post and Friedberg–Muchnik. A natural solution must relativize to an operation on degrees. Yet for each operator that always produces a strictly intermediate degree, one of the four permutations changes the output degree on a Turing-cofinal set of oracles.

## From the paper to Lean

- **Theorem 1.1.** In [DncTheoremB.lean](DncTheoremB.lean), `FourDNC.no_middle_four` rules out strict intermediacy throughout a cone under the four symmetries. The paper obtains the cofinal formulation by intersecting finitely many cones. The declaration `FourDNC.sacks_post` gives the negative answer to Sacks’s degree-invariant Post’s problem.
- **Theorem 1.2 and Corollary 1.3.** [FourPageOne.lean](FourPageOne.lean) states the dichotomies with the four permutations specified explicitly. [DncPageOne.lean](DncPageOne.lean) proves the combined statement as `FourDNC.page_one`.
- **Section 9.** The paper gives a table of declarations and describes the verification procedure. [Reproduce the checks](#reproduce-the-checks) below gives the commands. The quantitative bound in Corollary 8.2 is a further deduction in the paper and has no separate Lean proof here.

The proof map and the [mathematical review](review/ProofReview.pdf) retain the numbering of the 27 December 2026 draft, *Four permutations and diagonal noncomputability*. Some additional results from that draft are also included here.

## The shortest route to the statements

1. Read [FourStatement.lean](FourStatement.lean) for the definition of a set as a total binary oracle, Turing reducibility, interleaving and the infinite Bernoulli product. This file imports mathlib alone.
2. Read [FourPageOne.lean](FourPageOne.lean), which imports only FourStatement. It specifies the two shifts and the two exchanges in coordinates. Its proposition `PageOne.TheoremsAB` states Theorems A and B and the negative Sacks conclusion together. `PageOne.Hypotheses` lists the properties used of a numbering, including universal partial evaluation, coverage, computable specialization and openness of halting. The statement requires an example of such a numbering.
3. Read [DncPageOne.lean](DncPageOne.lean) for `FourDNC.page_one`, the proof of exactly that proposition. The proof checks distinctness of all four permutations and primitive recursiveness of their inverses. It also checks that the diagonal halting set has the degree of the jump. [FourPermutationsDNC.lean](FourPermutationsDNC.lean) prints the types and axiom reports of the principal theorems.

The order of quantifiers matters. The permutations are fixed before the cone base. The base determines a single law, supported on its cone, before the Borel function and even before the given numbering. Only the degree of the join must be invariant under the four maps. A diagonal witness is a total natural-valued function, and the program computing it may vary with the input real.

There is also an independent formulation without a choice of program numbering. In `FourStatement.Avoid` one can avoid each partial function computable from the first oracle by a total function computable from the second oracle. Applying this to the universal diagonal gives DNC. In the other direction, specialize a program ignoring its argument to each input of the partial function. See `avoid_intrinsic`. The predicate `FourStatement.Sacks` allows an arbitrary Borel output with the index witnessing relative enumerability allowed to vary. Incompleteness means failure to compute some relative c.e. set. See `negative_sacks`.

## Proof map

Except where indicated, declarations in the table belong to the namespace `FourDNC`. The companion [mathematical review](review/ProofReview.pdf) explains the estimates and the differences between the manuscript and the implementation.

| Draft | Source files | Entry points |
| --- | --- | --- |
| §1 | DncPrograms, DncAvoid, DncArray | `numbering_exists`, `Numbering.at_oracle`, `measurable_avoid`, `disjoint_events`, `gen_pr` |
| §2 | DncFixed, DncName, DncRationals | `fixed_parameter`, `Majorant.on_cone`, `names_ae`, `ComputesName` |
| §3 | DncFoundation, DncArray | `SacksChecks.Bits.Swaps.variance`, `sample_var`, `zero_one` |
| §§4–5 | DncFoundation, DncTranslate, DncDetails | `SacksChecks.uniform_padding`, `translate`, `lemma_4_1` |
| §6, estimation | DncTally, DncEstimate, DncDetails | `joint_exhausts`, `joint_estimation`, `lemma_6_1` |
| §6, reconstruction | DncBounded, DncTable, DncSelection, DncVote, DncReconstruct | `Translator.reconstruction`, `lemma_6_2_on_cone` in DncDetails |
| §7 | DncSlices, DncFubini, DncDetails | `hard_name`, `lemma_7_1_on_cone` |
| §§8–9 | DncWords, DncMass, DncPacking, DncTests, DncRecovery, DncDetails | `finite_packing`, `read_heavy`, `lemma_8_1`, `diagonal_search`, `err_bound` |
| Theorem A | DncTheoremA | `positive_dnc`, `global_result`, `theoremA` |
| §10 | DncStages, DncArslanov, DncTheoremB | `arslanov`, `pointwise`, `theoremB`, `theoremAB`, `sacks_on_cone`, `sacks_post` |
| §11 before determinacy | DncCofinal | `cofinal_four`, `c_e_upper` |
| Direct statements | DncReference, DncDetails, DncPageOne, FourPermutationsDNC | `both_dichotomies`, `page_one`, `four_permutations_dnc`, `negative_sacks` |

[DncFoundation.lean](DncFoundation.lean) extracts the measure theory, coordinate actions, fixed point, finite lookup, recursive majority and oracle machinery from the earlier local SacksPostChecks development. The earlier conclusions of that proof and the earlier c.e. dichotomy have been removed. The current deduction goes through the Borel DNC argument and relative completeness.

## Additional results in the full package

[FourConeStatement.lean](FourConeStatement.lean) depends only on the mathlib-based FourStatement. [FourConeCheck.lean](FourConeCheck.lean) proves its three propositions, and [FourConsequences.lean](FourConsequences.lean) collects the results and their axiom reports.

| Draft | Files | Theorems |
| --- | --- | --- |
| Corollary 11.1 | DncCone, FourConeCheck | `corollary_11_1`, `cone_checked` |
| Finite REA completeness | DncTower, DncRoute, DncProject, DncMarkers, DncFiniteREA, DncLevels | `finite_rea_complete`, `finite_rea_pointwise` |
| Corollary 11.2 | DncEndpoints, FourConeCheck | `finite_iff`, `corollary_11_2`, `upper_checked`, `finite_endpoint`, `finite_no_middle` |
| Bounded changes | DncChanges, DncEndpoints | `nce_level`, `nce_no_middle` |
| Corollary 13.1 | DncPartI, FourConeCheck | `corollary_13_1`, `trichotomy_checked` |
| Page 14, example | DncCompact, DncTT, DncBasis, DncExample, DncExampleCheck | `Basis.choose_low`, `superlow_example`, `example_checked` |

[FourExampleStatement.lean](FourExampleStatement.lean) uses the original enumeration in both jumps and in the binary diagonal test. Truth tables consist of finite lists of conjunctions of questions with specified Boolean answers. [DncExampleCheck.lean](DncExampleCheck.lean) transfers the result to those jumps by computable reindexing of the queries. Equality of Turing degrees by itself would leave a gap in that transfer.

The [supplied Martin-Borel project](MartinInput/README.md) provides `Martin.borel_cone` for the passage to cones and `Martin.martin_borel` for Corollary 13.1. The finite REA criterion, bounded-change conversion and truth-table low basis argument are proved here independently of that project. The core can be built without any of the files in MartinInput.

## Reproduce the checks

Use Git, Elan and the included Lean 4.21.0 toolchain and dependency manifest. The mathlib revision is `308445d7985027f538e281e18df29ca16ede2ba3`. From the extracted project directory, run

```sh
lake exe cache get
lake build FourPermutationsDNC
lake env lean --run review/Replay.lean
```

To verify the cone results, the additional proofs and the supplied Martin modules, also run

```sh
lake build FourConsequences MartinProofs
lake env lean --run review/Replay.lean --extra
```

The recorded checks used local prebuilt dependencies at the exact revisions in the manifest. See [the version log](review/logs/versions.txt). No compiled proof objects are distributed. The default build only needs the core. On Windows a short extraction path helps avoid path-length limits.

### A single source file

The combined file is convenient for reading or checking in another mathlib v4.21.0 project. The following commands regenerate it, check it and replay its declarations in isolation. It imports mathlib modules only.

```sh
python review/combine.py ../FourPermutationsStandalone.lean
lake env lean -R .. -o .lake/build/lib/lean/FourPermutationsStandalone.olean ../FourPermutationsStandalone.lean
lake env lean --run review/Replay.lean --single
```

Individual files use local section scopes. The combined file can generate fewer auxiliary declarations because a single module can share generated proofs.

### What replay checks

[Replay.lean](review/Replay.lean) loads the imports with trust level zero. It restricts project imports outside the selected source modules to Init and mathlib. It checks safe, nonpartial project declarations with the Lean kernel and rejects project axioms and admitted proofs. It checks that the earlier endpoint and c.e. dichotomy declarations are absent, that the main proofs use the expected key lemmas, and which statements use the supplied archive. If Lean emits an identical auxiliary theorem name in several modules, every copy of the proof is checked under a distinct name after its type is matched.

For the [statements as printed by Lean](review/logs/statements.txt), run `lake env lean review/Inspect.lean` after building the included targets. The [build and replay logs](review/logs/) record the checks on the sources. The separate [integrity check](review/verify.py) verifies the SHA-256 file list, library boundaries and mathlib revision. Run `python review/verify.py` with Python 3.9 or later.

### Optional second checker

The [audit entry point](review/Entry.lean.in) uses the type checker in [Lean4Lean](https://github.com/digama0/lean4lean/tree/143d58a3e14e1e5e344fd1a18ee506329b48c307). It starts from an empty environment, follows the selected theorems into their transitive proof dependencies including mathlib, and rejects additional axioms. The preparation script reads the pinned revision from a Git clone. It supplies the new entry point without changing the type checker. Batteries comes from the proof project.

```sh
git clone https://github.com/digama0/lean4lean.git .lake/lean4lean-src
python review/prepare.py .lake/lean4lean-src
lake -d .lake/review build audit
lake env .lake/review/.lake/build/bin/audit
```

On Windows the executable ends in `.exe`. If the Batteries checkout is elsewhere, give its directory to `prepare.py` as the second argument. Append `--extra` to the last command to check all the additional targets. Use `--single` to check the combined file after compiling it as above. The checks used only `propext`, `Classical.choice` and `Quot.sound`. These are mathematical proofs in classical Lean with mathlib. They do not implement the syntax or proof calculus of ZFC.

The original 27 December draft `FourPermutationsDNC.pdf` had SHA-256 `8fcda248e09d9086cf5a0a5be1b18a63b985cf5bd0dac9d8bbe913afd53310ec`. The [review source](review/ProofReview.tex) compiles as a separate LaTeX document. Its mathematical text matches the companion PDF, whose headers, footers and bookmarks were added separately.
