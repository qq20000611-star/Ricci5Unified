import Ricci5.KummerB23
import Lean.Util.CollectAxioms

/- Two client checks. The first specializes the K3 estimate at ν = 3/2
and eliminates the squared strain from two curvature identities. The
second uses the actual residual and expands all nine terms of (2). -/
namespace B23Applications

section B2
open Metric MeasureTheory
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Ricci5.Kummer
open AxialGauge AxialGauge.Intrinsic

variable [FlatShape]
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩
variable {Ω Λ ι : Type*} {m : ℕ} {ref : Intrinsic.Metric}
  {atlas : MetricAtlas Λ ι ref} {regions : ∀ l, Regions (atlas.P l)}
  {M : Marking atlas.atlas Ω m} {U : Region Ω m} {a : Ω → ℝ}
  {ρ : Radii a M.s} {P : M.Volumes U ρ Resolved} {V₀ : ℝ}

theorem weight_and_curvature (aligned : atlas.Aligned regions)
    (limits : (MetricAtlas.physical aligned).Models) (inv : atlas.SmoothInverse)
    (C : Presentation P)
    (scale : ∀ w p, p ∈ U.dom w → (regions (M.idx w p)).scale.a = a w)
    (data : M.Inputs U a) (rf : M.RicciFlat U) (vol : 0 < V₀) :
    ∃ ε > 0, ∃ B : M.Correction (U.below a ε),
      Marking.Estimates B (P.factor V₀) a (3/2) ∧
      ∀ w f u, Marking.Admissible (U.below a ε) w f u →
        ∀ i x, x ∈ ball (0 : X) atlas.R →
          let g := M.fibre (P.factor V₀) w i
          let V := B.vector w i
          Axis.NN g V f u x =
            2 * scalar (axialMetric g V f (u 1)) (insertSlice (u 0) x) ∧
          TTKernel (g (f u)) (Axis.linear g V f u) x := by
  obtain ⟨ε, hs, B, h⟩ := b2_k3 aligned limits inv C scale data rf vol
  refine ⟨ε, hs, B, h.estimates _ (by norm_num), ?_⟩
  intro w f u hu i x hx
  have path := h.paths w f u hu
  have idn := path.exact_defect i x hx
  refine ⟨?_, path.heat i x hx⟩
  rw [idn.normal, idn.scalar_curvature]
  ring

end B2

section B3
open MeasureTheory Matrix Ricci5.Kummer
open Projection Projection.Tensor

variable {Ω X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [CompactSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : Central Ω X} {i : ι} {β : κ → ℝ} {p : Axial → Matrix ι κ ℝ}
  {z : Ω → Axial} {c d : Ω → ℝ} {u : Ω → X → Point} {Z : Ω → X → Test}

theorem expanded_estimate (m : MarkedStrip a H p z i β c d u Z)
    (e : a.z = .diagonal Ω) (low : SmallData a.domain (fun y => u y.1 y.2))
    (chart : ∀ n x, Coordinate.Realizes (u n x)) :
    ∃ K ≥ 1, ∀ n,
      let w := a.w n
      |scalarOp (scalar i β p) (z n) (c n) (d n) -
        Du (a.μ n) (u n) (Z n) (fun x => (chart n x).horizontal)| ≤
        K * (w.ε*w.a^2*(1+|Real.log w.a|) + w.ε^2*w.a^2 +
          w.ε*w.A*w.a^2 + w.A^2 + w.ε*w.a^3/w.L + w.A*w.a/w.L +
          w.ε*w.a^4/w.L^2 + w.A*w.a^2/w.L^2 + w.a^4/w.L^2) := by
  obtain ⟨_, eq, _, K, hK, bound⟩ := b3_hodge m e low chart
  refine ⟨K, hK, fun n => ?_⟩
  rw [eq n, sub_sub_cancel]
  simpa only [Scales.rhs_eq] using bound n

end B3

#print axioms weight_and_curvature
#print axioms expanded_estimate
end B23Applications

/- Check every declaration in the B2/B3 import closure, including private
proofs. Also check all source modules and the public names in AuditNames.
The main project audit separately checks the other chapters. -/
open Ricci5.Kummer
open Ricci5.Kummer.AxialGauge Ricci5.Kummer.Projection Ricci5.Kummer.Projection.Tensor
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 100000
#check Ricci5.Kummer.b2
#check Ricci5.Kummer.b2_inverse
#check Ricci5.Kummer.b2_k3
#check Ricci5.Kummer.b2_moving
#check Ricci5.Kummer.b3
#check Ricci5.Kummer.b3_flow
#check Ricci5.Kummer.b3_hodge
#check Ricci5.Kummer.b3_l2
#check Ricci5.Kummer.b3_finite
#check Ricci5.Kummer.b3_holder
#check Ricci5.Kummer.b3_terminal
#check Ricci5.Kummer.b3_finite_cylinders
#check Ricci5.Kummer.b3_translate
#check Ricci5.Kummer.b3_translate_family
#check Ricci5.Kummer.Projection.Tensor.TwoForms.Example.period_sign

#print axioms Ricci5.Kummer.b2
#print axioms Ricci5.Kummer.b2_inverse
#print axioms Ricci5.Kummer.b2_k3
#print axioms Ricci5.Kummer.b2_moving
#print axioms Ricci5.Kummer.b3
#print axioms Ricci5.Kummer.b3_flow
#print axioms Ricci5.Kummer.b3_hodge
#print axioms Ricci5.Kummer.b3_l2
#print axioms Ricci5.Kummer.b3_finite
#print axioms Ricci5.Kummer.b3_holder
#print axioms Ricci5.Kummer.b3_terminal
#print axioms Ricci5.Kummer.b3_finite_cylinders
#print axioms Ricci5.Kummer.b3_translate
#print axioms Ricci5.Kummer.b3_translate_family
#print axioms Ricci5.Kummer.Projection.Tensor.TwoForms.Example.period_sign

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let sectionFile := fun (stem : String) => stem.startsWith "KummerB2" || stem.startsWith "KummerB3"
  for term in [`B23Applications.weight_and_curvature, `B23Applications.expanded_estimate] do
    unless env.contains term do throwError "Missing client proof {term}"
    for ax in ← collectAxioms term do
      unless allowed.contains ax do throwError "{term} depends on {ax}"
  let mut seen : NameSet := {}
  let mut checked : NameSet := {}
  let mut chapter : NameSet := {}
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  let mut mods : Nat := 0
  let mut localThms : Nat := 0
  let mut localDecls : Nat := 0
  let mut localMods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Ricci5).isPrefixOf mod then
      let here := sectionFile mod.getString!
      if here then localMods := localMods + 1
      mods := mods + 1
      for ci in data.constants do
        if checked.contains ci.name then continue
        if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
        if let .thmInfo _ := ci then
          thms := thms + 1
          if here then localThms := localThms + 1
        unless env.contains ci.name do throwError "Missing declaration {ci.name}"
        checked := checked.insert ci.name
        decls := decls + 1
        if here then
          chapter := chapter.insert ci.name
          localDecls := localDecls + 1
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
          seen := seen.insert ax
  let mut files : Nat := 0
  for f in ← System.FilePath.readDir "Ricci5" do
    if f.path.extension == some "lean" then
      let some stem := f.path.fileStem | throwError "Invalid file {f.path}"
      if sectionFile stem then
        unless env.header.moduleNames.contains (Name.str `Ricci5 stem) do
          throwError "Unimported B2 or B3 module {stem}"
        files := files + 1
  unless files = localMods ∧ localMods > 0 do throwError "Module count mismatch"
  let mut listed : NameSet := {}
  let mut cnt : Nat := 0
  for line in (← IO.FS.readFile "AuditNames.txt").splitOn "\n" do
    let name := line.trimAscii.toString.toName
    if chapter.contains name then
      if listed.contains name then throwError "Duplicate entry {name}"
      listed := listed.insert name
      cnt := cnt + 1
  let required : List Name := [
    `Ricci5.Kummer.b2,
    `Ricci5.Kummer.b2_inverse,
    `Ricci5.Kummer.b2_k3,
    `Ricci5.Kummer.b2_moving,
    `Ricci5.Kummer.b3,
    `Ricci5.Kummer.b3_flow,
    `Ricci5.Kummer.b3_hodge,
    `Ricci5.Kummer.b3_l2,
    `Ricci5.Kummer.b3_finite,
    `Ricci5.Kummer.b3_holder,
    `Ricci5.Kummer.b3_terminal,
    `Ricci5.Kummer.b3_finite_cylinders,
    `Ricci5.Kummer.Projection.Tensor.Curve.FirstAt.derivative,
    `Ricci5.Kummer.Projection.Tensor.TimeMotion.first_zero,
    `Ricci5.Kummer.b3_translate,
    `Ricci5.Kummer.b3_translate_family,
    `Ricci5.Kummer.Projection.Tensor.TwoForms.Example.period_sign,
    `Ricci5.Kummer.AxialGauge.Atlas.Solvable,
    `Ricci5.Kummer.AxialGauge.Intrinsic.Presentation.geometry,
    `Ricci5.Kummer.AxialGauge.Intrinsic.MetricAtlas.realization,
    `Ricci5.Kummer.AxialGauge.Intrinsic.MetricAtlas.glue,
    `Ricci5.Kummer.AxialGauge.PhysicalAtlas.Models.estimate,
    `Ricci5.Kummer.AxialGauge.Marking.Inside.solve,
    `Ricci5.Kummer.AxialGauge.Marking.Geometry.unique_field,
    `Ricci5.Kummer.AxialGauge.Marking.Geometry.tt_kernel,
    `Ricci5.Kummer.AxialGauge.Marking.Along,
    `Ricci5.Kummer.AxialGauge.Marking.Conclusion,
    `Ricci5.Kummer.AxialGauge.Axis.Exact,
    `Ricci5.Kummer.AxialGauge.Marking.Estimates,
    `Ricci5.Kummer.AxialGauge.Marking.Solved.unique_dual,
    `Ricci5.Kummer.AxialGauge.Marking.Solved.estimates,
    `Ricci5.Kummer.AxialGauge.Marking.MovingLink.derivative,
    `Ricci5.Kummer.AxialGauge.Marking.Moving.dual,
    `Ricci5.Kummer.Projection.Graph.Signature.differential,
    `Ricci5.Kummer.Projection.Graph.Signature.unique,
    `Ricci5.Kummer.Projection.Scales.rhs_eq,
    `Ricci5.Kummer.Projection.admissible,
    `Ricci5.Kummer.Projection.Clock.change,
    `Ricci5.Kummer.Projection.Drift.terminal,
    `Ricci5.Kummer.Projection.Drift.solves,
    `Ricci5.Kummer.Projection.Drift.unique,
    `Ricci5.Kummer.Projection.Drift.motion,
    `Ricci5.Kummer.Projection.Drift.cylinder,
    `Ricci5.Kummer.Projection.Tensor.Cohomology.first_variation,
    `Ricci5.Kummer.Projection.Tensor.Cohomology.coordinate_integral,
    `Ricci5.Kummer.Projection.Tensor.Cohomology.path,
    `Ricci5.Kummer.Projection.Tensor.Cohomology.unique,
    `Ricci5.Kummer.Projection.Tensor.Calculus.riemannian,
    `Ricci5.Kummer.Projection.Tensor.AxialJet.coord,
    `Ricci5.Kummer.Projection.Tensor.Fibre.energy,
    `Ricci5.Kummer.Projection.Tensor.Fibre.projection,
    `Ricci5.Kummer.Projection.Tensor.Fibre.independent,
    `Ricci5.Kummer.Projection.Tensor.Phase.cancel,
    `Ricci5.Kummer.Projection.Tensor.Phase.projected_t,
    `Ricci5.Kummer.Projection.Tensor.Phase.projected_z,
    `Ricci5.Kummer.Projection.Tensor.Phase.projected_zz,
    `Ricci5.Kummer.Projection.Tensor.Coordinate.Realizes.flow,
    `Ricci5.Kummer.Projection.Tensor.Coordinate.Realizes.horizontal_eq,
    `Ricci5.Kummer.Projection.Tensor.Strip.quadratic,
    `Ricci5.Kummer.Projection.Tensor.Strip.estimate,
    `Ricci5.Kummer.Projection.Tensor.SmallData.of_size,
    `Ricci5.Kummer.Projection.Tensor.MarkedStrip.records,
    `Ricci5.Kummer.Projection.Tensor.Records.global,
    `Ricci5.Kummer.Projection.Tensor.TwoForms.model,
    `Ricci5.Kummer.Projection.Tensor.TwoForms.Direction.realize,
    `Ricci5.Kummer.Projection.Tensor.TwoForms.FramePath.path,
    `Ricci5.Kummer.Projection.Tensor.TwoForms.Presentation.realize,
    `Ricci5.Kummer.Projection.Tensor.TwoForms.Example.rate]
  for name in required do
    unless listed.contains name do throwError "Missing audited declaration {name}"
  logInfo m!"B2 and B3 passed. {localMods} modules, {localDecls} declarations, {localThms} theorems, {cnt} named checks including {required.length} key declarations."
  logInfo m!"Import closure passed. {mods} modules, {decls} declarations, {thms} theorems. Transitive axioms {seen.toList}."
