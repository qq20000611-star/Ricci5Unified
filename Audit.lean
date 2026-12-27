import Ricci5
import Lean.Util.CollectAxioms

/- Audit all constants in every imported project module, including private proofs.
   Also require the named checks from both predecessor projects to remain present. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut checked : NameSet := {}
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Ricci5).isPrefixOf mod then
      if mod != `Ricci5 then mods := mods + 1
      for ci in data.constants do
        if checked.contains ci.name then continue
        if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
        if let .thmInfo _ := ci then thms := thms + 1
        unless env.contains ci.name do throwError "Missing declaration {ci.name}"
        checked := checked.insert ci.name
        decls := decls + 1
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
          seen := seen.insert ax
  for file in ← System.FilePath.readDir "Ricci5" do
    if file.path.extension == some "lean" then
      let some stem := file.path.fileStem | throwError "Invalid file {file.path}"
      let name := Name.str `Ricci5 stem
      unless env.header.moduleNames.contains name do throwError "Unimported module {name}"
  let mut listed : NameSet := {}
  let mut n : Nat := 0
  for line in (← IO.FS.readFile "AuditNames.txt").splitOn "\n" do
    let s := line.trimAscii.toString
    unless s.isEmpty do
      let name := s.toName
      unless checked.contains name do throwError "Missing audited project declaration {name}"
      if listed.contains name then throwError "Duplicate audit entry {name}"
      listed := listed.insert name
      n := n + 1
  unless thms > 0 ∧ n ≥ 5263 do throwError "Incomplete audit"
  logInfo m!"{mods} modules, {decls} distinct declarations including {thms} theorems, {n} named checks. Transitive axioms: {seen.toList}."
