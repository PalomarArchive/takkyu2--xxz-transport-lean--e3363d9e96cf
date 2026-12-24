module

-- Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean and
-- https://github.com/takkyu2/mott-cycles-3d-lean (scripts/Interface.lean).
import Lean
import Lake.Check.Compare
import Lake.Check.Util
import all Lake.Check.Axioms

/-!
# Preflight of the public interfaces using the Lake comparison functions

This developer diagnostic uses the constant maps of the two independently
built modules before serialization. It must only read local builds whose
origin is known. The official comparison instead reads untrusted exports
and rechecks proofs with the kernels. This file is never imported by a proof.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

private def isLocalMod (mod : Name) : Bool :=
  mod == `Solution || mod == `Challenge || (`XXZ).isPrefixOf mod

/-- Forks from the same immutable Mathlib input so each side loads its own
project modules into a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  let mut origins : Array String := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if isLocalMod mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      unless data.constNames == data.constants.map (·.name) do
        throw (IO.userError s!"Inconsistent name table in {mod}")
      for ci in data.constants do
        let some merged := env.constants.map₁[ci.name]?
          | throw (IO.userError s!"Missing declaration {ci.name} from {mod}")
        unless merged == ci do
          throw (IO.userError s!"Inconsistent declaration {ci.name} from {mod}")
      origins := origins.push (toJson (mod.toString, data.constNames.map Name.toString)).compress
      locals := locals ++ data.constNames
  if n == "Solution" then
    IO.FS.writeFile ".lake/audit/origins.ndjson" (String.intercalate "\n" origins.toList ++ "\n")
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Records the full dependency graph used by Lake's axiom walk, including
direct references of opaque proofs, inductive declarations, and recursor rules,
using numeric indices to keep the intermediate file compact. -/
private def dependencyGraph (env : LeanExport.ExportedEnv) (locals : Array Name)
    (checked : Std.HashSet Name) : IO Unit := do
  let names := checked.toArray
  let localSet := Std.HashSet.ofArray locals
  let mut index : Std.HashMap Name Nat := {}
  for n in names, i in [:names.size] do
    index := index.insert n i
  let handle ← IO.FS.Handle.mk ".lake/audit/graph.ndjson" .write
  for n in names do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing vertex {n}")
    let kind := match ci with
      | .thmInfo .. => "theorem"
      | .defnInfo .. => "definition"
      | .axiomInfo .. => "axiom"
      | .quotInfo .. => "quotient"
      | .opaqueInfo .. => "opaque"
      | .inductInfo .. => "inductive"
      | .ctorInfo .. => "constructor"
      | .recInfo .. => "recursor"
    let collect : StateM (Std.HashSet Name) Unit :=
      Lake.Check.runForUsedConsts ci (fun d => modify (·.insert d))
    let mut refs : Array Nat := #[]
    for d in (collect.run {}).2 do
      if d != n then
        let some i := index[d]? | throw (IO.userError s!"Missing edge to {d}")
        refs := refs.push i
    handle.putStrLn (toJson (n.toString, kind, localSet.contains n, refs)).compress
  handle.flush
  IO.println s!"Recorded dependencies for {names.size} declarations, including external libraries."

/-- Starts the Lake axiom traversal at every local kernel declaration,
including private lemmas, generated auxiliaries, constructors, and recursors. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let mut roots := #[]
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Non-total or unchecked implementation {n}")
    roots := roots.push n
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := roots, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  if label == "Solution" then dependencyGraph env locals checked.checked
  let distinct := (Std.HashSet.ofArray locals).size
  IO.println s!"{label} checked {locals.size} entries ({distinct} distinct names), including {proofs} theorem and {models} definition entries."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  IO.FS.createDirAll ".lake/audit"
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib.Analysis.Matrix.Spectrum}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  auditAll "Solution" solution locals permitted
  for goal in names do
    let some (.thmInfo q) := challenge.constMap[goal]?
      | throw (IO.userError s!"Missing statement {goal}")
    let some (.thmInfo t) := solution.constMap[goal]?
      | throw (IO.userError s!"Missing proof {goal}")
    unless q.levelParams.isEmpty && t.levelParams.isEmpty &&
        q.value.getLambdaBody.isSorry && !q.value.getLambdaBody.isSyntheticSorry do
      throw (IO.userError s!"Unexpected shape of the statement or proof for {goal}")
    unless q.toConstantVal == t.toConstantVal do
      throw (IO.userError s!"Theorem types differ at {goal}")
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  IO.println s!"{names.size} independent statement placeholders, outside the solution."
  let model := challengeLocals.filter (fun n => (`XXZ).isPrefixOf n && !names.contains n &&
    !n.isInternal)
  IO.ofExcept (Lake.Check.compareAt challenge solution permitted #[] (primitives ++ model))
  IO.println s!"{model.size} model declarations match, including their definition bodies."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"Verified types and dependencies for all {names.size} comparison targets."
  IO.println "Local interface check only. No export or kernel replay."
