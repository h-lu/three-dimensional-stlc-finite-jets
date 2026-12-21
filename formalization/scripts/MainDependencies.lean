/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import STLC3
import Lean

/-!
Report the dependency closure of just the proof of Theorem 1.2. The
whole-library audit lives in Inspect.lean. Each path printed below
consists of references in the types or values of kernel constants.
-/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let root := `STLC3.theorem_1_2
  let mut queue := #[root]
  let mut parent : NameMap Name := {}
  let mut index := 0
  let mut modules : NameHashSet := {}
  let mut localCount := 0
  let mut theoremCount := 0
  let mut axioms : NameHashSet := {}
  while index < queue.size do
    let name := queue[index]!
    index := index + 1
    let some info := kernel.find? name | throwError "Missing declaration {name}"
    if let some mod := env.getModuleIdxFor? name then
      let key := env.header.moduleNames[mod.toNat]!
      if (`STLC3).isPrefixOf key then
        modules := modules.insert key
        localCount := localCount + 1
        if info.isTheorem then theoremCount := theoremCount + 1
    if info.isAxiom then axioms := axioms.insert name
    for dep in info.getUsedConstantsAsSet do
      if dep != root && !parent.contains dep then
        parent := parent.insert dep name
        queue := queue.push dep
  IO.println s!"{root} reaches {index} constants including itself"
  IO.println s!"Local subset: {localCount} entries, {theoremCount} theorems, {modules.size} modules"
  IO.println s!"Axioms {axioms.toArray.qsort Name.lt}"
  for target in #[`STLC3.Graphs.exclude_axis,
      `STLC3.Hierarchy.Family.Node.Window.fast_group,
      `STLC3.Hierarchy.Family.Node.Comparable.short,
      `STLC3.Hierarchy.Family.Node.Zone.decreasing,
      `STLC3.Hierarchy.Family.Node.Passage.improvement,
      `STLC3.Hierarchy.Family.Node.Sorting.terminal_floor,
      `STLC3.System.backward_chain] do
    if !parent.contains target then
      IO.println s!"No path to {target}"
      continue
    let mut here := target
    let mut path := [target]
    while here != root do
      let some prev := parent.get? here | throwError "Incomplete path from {root} to {target}"
      path := prev :: path
      here := prev
    IO.println <| String.intercalate " → " <| path.map fun n => n.toString
