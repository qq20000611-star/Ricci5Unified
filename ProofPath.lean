import Ricci5
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-!
Inspect direct project-constant references in the kernel declarations.
Set RICCI_ROOT and/or RICCI_TARGETS (a comma-separated list) to change
the queries. Traversal includes types, values and private declarations.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : NameMap Name := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Ricci5).isPrefixOf m then
      for ci in data.constants do
        modules := modules.insert ci.name m
  let root := ((← IO.getEnv "RICCI_ROOT").getD "Ricci5.Kummer.closed_solution").trimAscii.toString.toName
  let query := (← IO.getEnv "RICCI_TARGETS").getD
    "Ricci5.Convey.inverse,Ricci5.Kummer.MovingCap.a3_material,Ricci5.Covering.bounded,Ricci5.Cliff.escape"
  let targets := (query.splitOn ",").map fun s => s.trimAscii.toString.toName
  for n in root :: targets do
    unless modules.contains n do
      throwError "Unknown project declaration {n}. Please use the full name."
  -- Breadth-first search. Record the first predecessor of each visited name.
  let mut queue := #[root]
  let mut parent : NameMap Name := {}
  parent := parent.insert root root
  let mut i : Nat := 0
  while i < queue.size do
    let n := queue[i]!
    i := i+1
    let some ci := env.find? n | throwError "Missing declaration {n}"
    for k in ci.getUsedConstantsAsSet do
      if modules.contains k && !parent.contains k then
        parent := parent.insert k n
        queue := queue.push k
  logInfo m!"{root} reaches {queue.size} project declarations including itself."
  for target in targets do
    unless parent.contains target do
      logInfo m!"{target} is imported. No project dependency path from {root}."
      continue
    let mut route := [target]
    let mut n := target
    while n != root do
      let some p := parent.find? n | throwError "Missing predecessor of {n}"
      route := p :: route
      n := p
    let rows ← route.mapM fun k => do
      let mod := (modules.find? k).getD .anonymous
      let file := mod.toString.replace "." "/" ++ ".lean"
      let some r ← findDeclarationRanges? k | return s!"{k}    [{file}]"
      return s!"{k}    [{file}:{r.selectionRange.pos.line}]"
    let path := String.intercalate "\n  → " rows
    logInfo m!"{route.length - 1} edges to {target}\n    {path}"
