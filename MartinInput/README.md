# Source of the optional Martin results

This is a source-only working copy of the proof modules in the supplied `Martin-Borel.zip`. Its SHA-256 digest was `086b57015a3c5da93959c9c27f207a2d9e36dad822dedb82ed57b7910c834a3f`. All 103 Lean files are included. The original source credits and licenses are preserved in [NOTICE.md](NOTICE.md), [LICENSE](LICENSE) and [FixedPointTheorems/LICENSE](FixedPointTheorems/LICENSE).

The sole change to the Lean sources is a consistent namespace substitution in 65 files. The original `SacksChecks` namespace is called `MartinArchiveChecks` in this copy to avoid collisions with the local foundations. Each of those files has a leading comment identifying the change. The other 38 are byte-for-byte identical. The package check compared all files to the original archive.

[UPSTREAM-README.md](UPSTREAM-README.md) is the supplied README, included for its mathematical guide. Build this copy using the [parent project's instructions](../README.md). The parent Lake configuration declares the `MartinProofs` library. The original project's build scripts and generated objects are omitted.

[DncCone.lean](../DncCone.lean) imports Games for `Martin.borel_cone`. [DncPartI.lean](../DncPartI.lean) also imports MartinBorel for `Martin.martin_borel`. The main theorems are checked without this library.
