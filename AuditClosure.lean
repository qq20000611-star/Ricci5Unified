import Ricci5.KummerClosure
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
Regression tests for the closed five-dimensional example.
The chart definition and the tensor-bundle API are checked separately.
No extra data are supplied to the examples.
-/
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.ClosureAudit

/-- Check every quantifier in the original chart formulation. -/
theorem closed :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace Space5 M),
      CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
      IsManifold 𝓘(ℝ,Space5) ∞ M ∧
      ∃ T : ℝ, 0 < T ∧ ∃ g : ChartRicciFlow M T,
        (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |g.scalar t x| ≤ B) ∧
        Tendsto (fun t => sSup (range (g.riemannNorm t))) (𝓝[<] T) atTop ∧
        ¬ ∃ T' : ℝ, T < T' ∧ ∃ e : ChartRicciFlow M T',
          ∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target :=
  closed_five_counterexample

/-- Check the extension claim with its premises expanded. -/
theorem refutation :
    ¬ (∀ (M : Type) [TopologicalSpace M] [ChartedSpace Space5 M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
      [IsManifold 𝓘(ℝ,Space5) ∞ M] (T : ℝ), 0 < T → ∀ g : ChartRicciFlow M T,
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |g.scalar t x| ≤ B) →
      ∃ T' : ℝ, T < T' ∧ ∃ e : ChartRicciFlow M T',
        ∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target) :=
  scalar_extension_criterion_false

open Kummer
section
local instance : FlatShape := squareShape

/-- On the chosen Kummer surface, obtain high curvature at every sufficiently
late time, preserving the other conclusions about the same solution. -/
theorem concrete :
    KummerK3 ∧ ∃ T : ℝ, 0 < T ∧ ∃ g : ChartRicciFlow (Resolved × Circle) T,
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |g.scalar t x| ≤ B) ∧
      (∀ A : ℝ, ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧ ∃ x, A < g.riemannNorm t x) ∧
      ¬ ∃ U : ℝ, T < U ∧ ∃ e : ChartRicciFlow (Resolved × Circle) U,
        ∀ t ∈ Ico 0 T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target := by
  obtain ⟨k,T,h,g,b,v,m⟩ := square_counterexample
  exact ⟨k,T,h,g,b,g.late_points h v,m⟩

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
local notation "𝓘₅" => 𝓘(ℝ,Space5)

/-- The native Ricci flow has no extension even under agreement only
on some left neighborhood of the singular time. -/
theorem intrinsic :
    KummerK3 ∧
    ∃ (T : ℝ) (h : 0 < T) (S : SolutionOn (I:=𝓘₅) (M:=FiveManifold) (.closedOpen 0 T h)),
      IsSolutionOn S ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ B) ∧
      Tendsto (fun t => sSup (range (fun x : FiveManifold =>
        tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x))))
        (𝓝[<] T) atTop ∧
      ¬ ∃ (U : ℝ) (d : T < U) (R : SolutionOn (I:=𝓘₅) (M:=FiveManifold) (.closedOpen 0 U (h.trans d))),
        IsSolutionOn R ∧ R.base.metric =ᶠ[𝓝[<] T] S.base.metric :=
  ⟨kummer_k3,intrinsic_counterexample⟩

open DifferentialGeometry.Geometry.Operator in
/-- Use the ordinary right derivative at zero and the full tensor norm of
the same solution. The library's open-time equation alone would not suffice. -/
theorem initial :
    ∃ (T : ℝ) (h : 0 < T) (S : SolutionOn (I:=𝓘₅) (M:=FiveManifold) (.closedOpen 0 T h)),
      IsSolutionOn S ∧
      (∀ (x : FiveManifold) (v w : TangentSpace 𝓘₅ x),
        HasDerivWithinAt (fun s => (S.base.metric s).inner x v w)
          (-2 * ricciTensor (I:=𝓘₅) (S.base.metric 0) x v w) (Ici 0) 0) ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ B) ∧
      Tendsto (fun t => sSup (range (fun x : FiveManifold =>
        tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x))))
        (𝓝[<] T) atTop := by
  obtain ⟨-,-,-,-,-,-,-,-,T,h,_,S,u,-,e,-,-,b,p,-⟩ := closed_solution
  refine ⟨T,h,S,u,?_,b,p⟩
  intro x v w
  exact (e 0 ⟨le_rfl,h⟩ x v w).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE h)
end
end Ricci5.ClosureAudit

#print axioms Ricci5.Kummer.finite_maximal_bounded_scalar
#print axioms Ricci5.Kummer.counterexample
#print axioms Ricci5.Kummer.square_counterexample
#print axioms Ricci5.closed_five_counterexample
#print axioms Ricci5.scalar_extension_criterion_false
#print axioms Ricci5.Kummer.intrinsic_counterexample

#print axioms Ricci5.Kummer.closed_solution
#print axioms Ricci5.closed_five_intrinsic
#print axioms Ricci5.ClosureAudit.initial
#print axioms Ricci5.ClosureAudit.closed
#print axioms Ricci5.ClosureAudit.refutation
#print axioms Ricci5.ClosureAudit.concrete
#print axioms Ricci5.ClosureAudit.intrinsic

/- Compute reachability from the actual types and proof terms, independently
of import names or the order of the files in the chapter list. -/
open Lean in
private def proofDependencies (env : Environment) (project : NameSet) (root : Name) :
    Elab.Command.CommandElabM NameSet := do
  let mut found : NameSet := {}
  let mut todo : List Name := [root]
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if found.contains n then continue
    found := found.insert n
    let some ci := env.find? n | throwError "Unknown constant {n}"
    for k in ci.getUsedConstantsAsSet do
      if project.contains k && !found.contains k then todo := k :: todo
  return found

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut chapters : NameSet := {}
  for line in (← IO.FS.readFile "AuditClosureModules.txt").splitOn "\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let m := s.toName
    if chapters.contains m then throwError "Duplicate chapter {m}"
    unless (`Ricci5).isPrefixOf m && env.header.moduleNames.contains m do
      throwError "Missing project chapter {m}"
    chapters := chapters.insert m
  let mut project : NameSet := {}
  let mut checked : NameSet := {}
  let mut seen : NameSet := {}
  let mut thms : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Ricci5).isPrefixOf m do continue
    for ci in data.constants do
      project := project.insert ci.name
      unless chapters.contains m do continue
      if checked.contains ci.name then continue
      unless env.contains ci.name do throwError "Missing declaration {ci.name}"
      if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
      if let .thmInfo _ := ci then thms := thms + 1
      checked := checked.insert ci.name
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
        seen := seen.insert ax
  let mut listed : NameSet := {}
  for line in (← IO.FS.readFile "AuditNames.txt").splitOn "\n" do
    let n := line.trimAscii.toString.toName
    if checked.contains n then
      if listed.contains n then throwError "Duplicate audit entry {n}"
      listed := listed.insert n
  unless chapters.toList.length ≥ 2050 ∧ checked.toList.length ≥ 19117 ∧
      thms ≥ 13474 ∧ listed.toList.length ≥ 11188 do
    throwError "Incomplete closure audit"
  let some raw := env.find? `Ricci5.closed_five_intrinsic | throwError "Missing library formulation"
  for n in raw.type.getUsedConstants do
    if project.contains n then throwError "Project constant in the library statement: {n}"
  logInfo m!"The type of {raw.name} has no project constants."
  let targets : List (Name × List Name) := [
    (`Ricci5.closed_five_intrinsic, [`Ricci5.Kummer.closed_solution]),
    (`Ricci5.Kummer.finite_maximal_bounded_scalar, [
      `Ricci5.Kummer.Residual.Shift.operator_classical, `Ricci5.Kummer.Residual.Base.insertion,
      `Ricci5.Kummer.Terminal.a4, `Ricci5.Kummer.Terminal.heat_theory,
      `Ricci5.Kummer.Terminal.seed_theory, `Ricci5.Kummer.Terminal.fixed_theory,
      `Ricci5.Kummer.AxisChart.form_eq, `Ricci5.Kummer.AxisHeat.Estimate.sup,
      `Ricci5.HeatGauge.Classical.deturck, `Ricci5.Bootstrap.Interior.classical,
      `Ricci5.Junction.admissible, `Ricci5.Convey.inverse, `Ricci5.Nonlinear.solutions,
      `Ricci5.Nonlinear.exists_branch, `Ricci5.Flux.small, `Ricci5.Fluid.curved,
      `Ricci5.Final.prepared, `Ricci5.Covering.bounded, `Ricci5.Cliff.escape,
      `Ricci5.Weld.marked, `Ricci5.World.endpoint, `Ricci5.Final.flow]),
    (`Ricci5.closed_five_counterexample, [
      `Ricci5.Kummer.kummer_k3, `Ricci5.Kummer.counterexample,
      `Ricci5.Kummer.finite_maximal_bounded_scalar]),
    (`Ricci5.scalar_extension_criterion_false, [
      `Ricci5.Kummer.finite_maximal_bounded_scalar,
      `Ricci5.FiniteMaximalBoundedScalarOn.refutes]),
    (`Ricci5.Kummer.square_counterexample, [
      `Ricci5.Kummer.kummer_k3, `Ricci5.Kummer.finite_maximal_bounded_scalar]),
    (`Ricci5.Kummer.intrinsic_counterexample, [
      `Ricci5.Kummer.finite_maximal_bounded_scalar, `Ricci5.TotalMetric.intrinsic,
      `Ricci5.TotalMetric.solves, `Ricci5.TotalMetric.scalar, `Ricci5.TotalMetric.diverges,
      `Ricci5.TotalMetric.maximal]),
    (`Ricci5.Kummer.closed_solution, [
      `Ricci5.Kummer.counterexample, `Ricci5.Kummer.kummer_k3,
      `Ricci5.TotalMetric.smooth, `Ricci5.TotalPDE.evolution_including_initial,
      `Ricci5.TotalMetric.read, `Ricci5.TotalMetric.scalar, `Ricci5.TotalMetric.curvature_eq,
      `Ricci5.TotalMetric.diverges, `Ricci5.ChartRicciFlow.no_late_extension,
      `Ricci5.TotalMetric.maximal])]
  for (root, required) in targets do
    unless listed.contains root do throwError "Unlisted target {root}"
    let found ← proofDependencies env project root
    for n in required do
      unless found.contains n do throwError "No proof dependency from {root} to {n}"
    logInfo m!"{root} reaches {found.toList.length} project constants including itself. {required.length} required dependencies checked."
  for n in [`Ricci5.ClosureAudit.closed, `Ricci5.ClosureAudit.refutation,
            `Ricci5.ClosureAudit.concrete, `Ricci5.ClosureAudit.intrinsic,
            `Ricci5.ClosureAudit.initial] do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
  logInfo m!"Closure audit passed. {chapters.toList.length} modules, {checked.toList.length} distinct declarations, {thms} theorems, {listed.toList.length} named checks. Transitive axioms {seen.toList}."
