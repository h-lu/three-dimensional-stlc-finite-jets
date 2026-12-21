/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Audit design based on the Apache-2.0 four-dimensional verification/Inspect.lean
by Haibo Lu, revision b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5.
Adapted for STLC3, including per-module reporting and independent dependency checks.
-/
import STLC3
import Lean

open Lean

/-!
Inspect the actual kernel constants. In particular, checking a sample of named
theorems is not a substitute for traversing the entire project. This file is
a consumer only and is never imported by the proof.
-/

#eval show CoreM Unit from do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let mut pending : Array Name := #[]
  let mut count := 0
  let mut modules := 0
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    unless (`STLC3).isPrefixOf mod do continue
    let block := env.header.moduleData[idx]!
    let imports := block.imports.map (·.module)
    for dep in imports do
      unless dep == `Init || (`Mathlib).isPrefixOf dep ||
          (mod != `STLC3.Statement && (`STLC3).isPrefixOf dep) do
        throwError "Unexpected direct dependency {mod} → {dep}"
    modules := modules + 1
    let mut proofs := 0
    for name in block.constNames do
      let some info := kernel.find? name | throwError "Missing local declaration {name}"
      if info.isAxiom || info.isPartial || info.isUnsafe then
        throwError "Invalid local declaration {name}"
      if info.isTheorem then proofs := proofs + 1
      pending := pending.push name
    count := count + proofs
    IO.println s!"module {mod} {block.constNames.size} declarations {proofs} theorems"
  for n in #[`STLC3.Theorem_1_2, `STLC3.theorem_1_2, `STLC3.System.Solves,
      `STLC3.System.Region.uniform_flow, `STLC3.System.sameJet_iff_mixed,
      `STLC3.System.STLC.powerBall, `STLC3.System.PowerBall.jetPersistence] do
    if !pending.contains n then throwError "Missing required constant {n}"
  let some (.thmInfo main) := kernel.find? `STLC3.theorem_1_2
    | throwError "Expected a theorem named STLC3.theorem_1_2"
  unless main.levelParams.isEmpty && main.type == mkConst `STLC3.Theorem_1_2 do
    throwError "Main theorem does not have the exact type STLC3.Theorem_1_2"
  IO.println "Main theorem STLC3.theorem_1_2 : STLC3.Theorem_1_2"
  IO.println s!"Project totals {modules} modules {pending.size} declarations {count} theorem entries"
  let mut visited : NameHashSet := {}
  let mut axioms : NameHashSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some info := kernel.find? n | throwError "Unresolved dependency {n}"
    if info.isPartial || info.isUnsafe then throwError "Non-kernel dependency {n}"
    if info.isAxiom then
      if !#[`propext, `Classical.choice, `Quot.sound].contains n then
        throwError "Disallowed axiom {n}"
      axioms := axioms.insert n
    for dep in info.getUsedConstantsAsSet do
      unless visited.contains dep do pending := pending.push dep
  IO.println s!"Transitive constants {visited.size}"
  IO.println s!"Axioms {axioms.toArray.qsort Name.lt}"
  IO.println "Dependency audit passed"
