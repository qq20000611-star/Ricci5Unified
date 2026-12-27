import Ricci5.KummerB1GluingExample
import Lean.Util.CollectAxioms

/- Audit only the import closure of B1. A separate full audit covers
the entire project and the historical named declaration list. -/
open Ricci5.Kummer Ricci5.Kummer.Forms
open Ricci5.Kummer.Forms.IndependentMarking Ricci5.Kummer.Forms.IndependentMarking.Length
open Ricci5.Kummer.PeriodChart Ricci5.Kummer.PeriodFrame
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 100000
#check Ricci5.Kummer.b1
#check Ricci5.Kummer.b1_gluing
#check Ricci5.Kummer.B1Example.specified
#check Ricci5.Kummer.B1Example.prescribed_inputs
#print axioms Ricci5.Kummer.b1
#print axioms Ricci5.Kummer.B1Example.specified
#print axioms Ricci5.Kummer.b1_gluing
#print axioms Ricci5.Kummer.B1Example.prescribed_inputs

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

  let required : List Name := [
    `Ricci5.Kummer.b1,
    `Ricci5.Kummer.b1_gluing,
    `Ricci5.Kummer.B1Example.prescribed_inputs,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.Substitution.estimates,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.inputClosedTail,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.inputGram,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.gluing_parameters,
    `Ricci5.Kummer.B1Example.specified,
    `Ricci5.Kummer.kummer_k3,
    `Ricci5.Kummer.FlatHyperKahler.presentation,
    `Ricci5.Kummer.FlatHyperKahler.closedBall_identity,
    `Ricci5.Kummer.Forms.IndependentMarking.Paths.resolved_simply_connected,
    `Ricci5.Kummer.Forms.IndependentMarking.Mode.KernelAt,
    `Ricci5.Kummer.Forms.IndependentMarking.GluingEstimate.core_mixed,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.PhysicalBounds.common_bounds,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.PhysicalFamily.closed_tail,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.gram_integrable,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.gram_derivatives,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.exact_chart,
    `Ricci5.Kummer.Forms.IndependentMarking.Length.b1_in_units,
    `Ricci5.Kummer.Forms.IndependentMarking.b1_hyperkahler]
  for name in required do
    unless checked.contains name do throwError "Missing B1 declaration {name}"
  logInfo m!"B1 passed. {mods} modules, {decls} distinct declarations including {thms} theorems, {required.length} named checks. Transitive axioms: {seen.toList}."
