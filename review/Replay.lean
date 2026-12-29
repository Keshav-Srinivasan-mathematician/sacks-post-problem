import Lean
import Lean.Replay

/-!
Recheck all project proofs with the ordinary Lean kernel.
Run from the project root after building. The optional --extra mode
also expects all the modules of MartinProofs to have been built.
-/

open Lean

def core : List Name :=
  [`DncFoundation, `FourStatement, `DncPrograms, `DncAvoid, `DncArray, `DncTranslate, `DncFixed, `DncName, `DncWords, `DncMass, `DncPacking, `DncTests, `DncRecovery, `DncTally, `DncEstimate, `DncBounded, `DncTable, `DncSelection, `DncVote, `DncReconstruct, `DncSlices, `DncFubini, `DncTheoremA, `DncStages, `DncArslanov, `DncTheoremB, `DncReference, `DncRationals, `DncCofinal, `DncDetails, `FourPageOne, `DncPageOne, `FourPermutationsDNC]

def more : List Name :=
  [`DncCone, `DncPartI, `DncTower, `DncRoute, `DncProject, `DncMarkers, `DncFiniteREA, `DncLevels, `DncChanges, `DncEndpoints, `DncCompact, `DncTT, `DncBasis, `DncExample, `FourExampleStatement, `DncExampleCheck, `FourConeStatement, `FourConeCheck, `FourConsequences]

def fromArchive : IO (List Name) := do
  let mut l := []
  for p in ← System.FilePath.walkDir "MartinInput" do
    if p.extension == some "lean" then
      let parts := (p.withExtension "").components.drop 1
      l := (String.intercalate "." parts).toName :: l
  return l.mergeSort Name.quickLt

abbrev Data := Std.HashMap Name ConstantInfo

partial def reach (ds : Data) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let some ci := ds[n]? | return seen
  let mut used := seen.insert n
  for child in ci.getUsedConstantsAsSet do
    used := reach ds child used
  return used

def prior : List Name :=
  [`SacksChecks.sacks, `SacksChecks.sacks_turing, `SacksChecks.sacks_index,
   `SacksChecks.sacks_cone, `SacksChecks.sacks_endpoint, `SacksChecks.sacks_domains,
   `SacksChecks.Effective.sacks_of_brouwer, `SacksChecks.Effective.ce_dichotomy, `SacksChecks.four_permutations,
   `SacksChecks.Grid.bit_dichotomy, `SacksChecks.Effective.Cone.alternative]

def checkTarget (ds : Data) (checked : Environment) (archive : NameSet)
    (n : Name) (required : List Name) (external : Bool) : IO Unit := do
  let some (.thmInfo _) := checked.find? n
    | throw (IO.userError s!"missing theorem {n}")
  let deps := reach ds n {}
  unless deps.contains n do throw (IO.userError s!"not local: {n}")
  for t in prior do
    if deps.contains t then throw (IO.userError s!"{n} uses earlier conclusion {t}")
  for t in required do
    unless deps.contains t do throw (IO.userError s!"{n} expected to use {t}")
  let mut touched := false
  for t in deps do
    if archive.contains t then touched := true
  if n != `FourDNC.trichotomy_checked && n != `FourDNC.corollary_13_1 then
    if deps.contains `Martin.martin_borel || deps.contains `Martin.borel_partI then
      throw (IO.userError s!"unexpected dependence on Borel Part I for {n}")
  unless external == touched do throw (IO.userError s!"unexpected archive status for {n}")
  IO.println s!"{n}: checked, {deps.toList.length} project constants, Martin archive = {touched}"

/-- Lean can generate an equation lemma in several modules on demand.
    Keep every proof, assigning a fresh name to additional copies. -/
def additional (a b : ConstantInfo) (k : Nat) : IO ConstantInfo := do
  let .thmInfo t := a | throw (IO.userError s!"duplicate non-theorem {a.name}")
  let .thmInfo u := b | throw (IO.userError s!"duplicate non-theorem {b.name}")
  unless t.type == u.type && t.levelParams == u.levelParams && t.all == u.all do
    throw (IO.userError s!"incompatible duplicate {t.name}")
  let n := Name.num (`ReviewExtra ++ t.name) k
  return .thmInfo { t with name := n, all := [n] }

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let extra := "--extra" ∈ args
  let old ← if extra then fromArchive else pure []
  let names := if extra then core ++ more ++ old else if "--single" ∈ args then
      [`FourPermutationsStandalone] else core
  let mut ds : Data := {}
  let mut archive : NameSet := {}
  let mut copies := 0
  let mut thms := 0
  let mut safe := 0
  let mut externals : NameSet := {}
  let mut imports : Array Import := #[]
  for n in names do
    let (mod, _) ← readModuleData (← findOLean n)
    for i in mod.imports do
      if !names.contains i.module && !externals.contains i.module then
        unless (`Mathlib).isPrefixOf i.module || (`Init).isPrefixOf i.module do
          throw (IO.userError s!"unexpected external import {i.module}")
        externals := externals.insert i.module
        imports := imports.push i
    for ci in mod.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"unexpected project axiom {ci.name}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"admitted proof {ci.name}")
      if let .thmInfo _ := ci then thms := thms + 1
      let ci ← if let some prev := ds[ci.name]? then
          copies := copies + 1
          additional ci prev copies
        else pure ci
      if ds.contains ci.name then throw (IO.userError s!"name collision {ci.name}")
      ds := ds.insert ci.name ci
      if old.contains n then archive := archive.insert ci.name
      safe := safe + 1
  IO.println s!"{names.length} project modules ({old.length} from MartinInput)"
  IO.println s!"{safe} safe, nonpartial constants including {thms} theorems"
  let base ← importModules imports {} (trustLevel := 0)
  for (n,d) in ds do
    if let some prev := base.find? n then
      copies := copies + 1
      let c ← additional d prev copies
      if ds.contains c.name || (base.find? c.name).isSome then
        throw (IO.userError s!"name collision {c.name}")
      ds := (ds.erase n).insert c.name c
  IO.println s!"Duplicate theorem proofs checked with fresh names: {copies}"
  for t in prior do
    if ds.contains t || (base.find? t).isSome then
      throw (IO.userError s!"earlier result present in the environment: {t}")
  let checked ← base.replay ds
  for (n,_) in ds do
    unless (checked.find? n).isSome do throw (IO.userError s!"unchecked constant {n}")
  IO.println "Kernel replay complete. Testing dependencies."
  let check := checkTarget ds checked archive
  check `FourDNC.page_one [`FourDNC.global_result, `FourDNC.arslanov, `FourDNC.gen_specified,
    `FourDNC.gen_distinct, `FourDNC.Explicit.dnc_iff, `FourDNC.Explicit.jump_degree] false
  check `FourDNC.both_dichotomies [`FourDNC.positive_dnc, `FourDNC.arslanov] false
  check `FourDNC.lemma_4_1 [`SacksChecks.uniform_padding] false
  check `FourDNC.lemma_6_1 [`FourDNC.joint_estimation] false
  check `FourDNC.lemma_6_2_on_cone [`FourDNC.Translator.reconstruction] false
  check `FourDNC.lemma_7_1_on_cone [`FourDNC.hard_name] false
  check `FourDNC.lemma_8_1 [`FourDNC.finite_packing] false
  check `FourDNC.theoremA [`FourDNC.global_result, `FourDNC.fixed_parameter] false
  check `FourDNC.theoremB [`FourDNC.global_result, `FourDNC.arslanov] false
  check `FourDNC.theoremAB [`FourDNC.global_result, `FourDNC.arslanov] false
  check `FourDNC.four_permutations_dnc [`FourDNC.global_result, `FourDNC.arslanov] false
  check `FourDNC.negative_sacks [`FourDNC.global_result, `FourDNC.arslanov] false
  check `FourDNC.sacks_post [`FourDNC.global_result, `FourDNC.arslanov] false
  check `FourDNC.cofinal_four [`FourDNC.global_result] false
  if extra then
    check `FourDNC.finite_iff [] false
    check `FourDNC.cone_checked [`FourDNC.corollary_11_1, `Martin.borel_cone] true
    check `FourDNC.upper_checked [`FourDNC.corollary_11_2, `FourDNC.finite_rea_complete] true
    check `FourDNC.trichotomy_checked [`FourDNC.corollary_13_1, `Martin.martin_borel] true
    check `FourDNC.finite_rea_complete [] false
    check `FourDNC.nce_level [] false
    check `FourDNC.example_checked [`FourDNC.Basis.choose_low, `FourDNC.Explicit.tt_jumps,
      `FourDNC.Explicit.map_computable] false
    check `FourDNC.superlow_example [`FourDNC.Basis.choose_low] false
    check `FourDNC.corollary_11_1 [`Martin.borel_cone, `FourDNC.global_result] true
    check `FourDNC.corollary_11_2 [`Martin.borel_cone, `FourDNC.finite_rea_complete] true
    check `FourDNC.nce_no_middle [`FourDNC.nce_level, `FourDNC.finite_rea_complete] true
    check `FourDNC.corollary_13_1 [`Martin.martin_borel, `FourDNC.global_result] true
  IO.println "All dependency checks passed. Earlier endpoint and dichotomy theorems unused."
