# Source credits

The files in BorelDet are from [Sven Manthe's formalization of Borel determinacy](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean/tree/6a38d993cfd0155e4c26616fd208fcae93e4fbb5), revision `6a38d993cfd0155e4c26616fd208fcae93e4fbb5`. Only transitive dependencies are included. They remain under the Apache License 2.0, supplied in LICENSE. The files `Proof/One/pre_lift.lean` and `Proof/One/strat.lean` include changes for compatibility with the pinned toolchain. Deprecations in `Basic/general.lean`, `Tree/tree_body.lean`, `Game/games.lean`, `Proof/Zero/lift.lean` and `Proof/One/lift.lean` have also been updated. Each modified source is marked at the top.

Local.lean is the project's earlier MartinLocal.lean, with the example invocation in its header adjusted to match the filename. It proves the local dichotomy using the two independent coordinate systems. The new modules import that proof and do not assume its conclusion.


The three cubical Sperner files in FixedPointTheorems are from [harfe's Lean fixed-point formalization](https://github.com/harfe/fixed-point-theorems-lean4/tree/11a9f041246d28374edae384241757f9a0cbd5e4/FixedPointTheorems). The files are the Lean 4.21 release-candidate version at revision `11a9f041246d28374edae384241757f9a0cbd5e4`. The project is MIT-licensed. Its [license](https://github.com/harfe/fixed-point-theorems-lean4/blob/770940ddf9878cf61952ed53d910b92bca841838/LICENSE) is reproduced in FixedPointTheorems/LICENSE. The development uses the theorem `fixed_point_unit_cube`.
