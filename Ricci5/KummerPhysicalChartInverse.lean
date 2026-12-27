import Ricci5.KummerPhysicalPotentialJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A marked real chart and any holomorphic chart at the same K3 point
are smoothly related on an actual neighbourhood, including the zero section. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder RealGeometry Forms FibreWeight Concentration RadialHodge

theorem inverse_physical_transition_order (n : WithTop ℕ∞) {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) [Nonempty (patchIndex c).domain] {z : E} (hz : z∈ball (0:E) h)
    {y : Resolved} (ey : realizedChart ok z=y) (F : SurfaceFrame y) :
    ∃ T : C2 → E, T F.parameter.val=z ∧ ContDiffAt ℝ n T F.parameter.val ∧
      ∀ f : Resolved → ℝ, inCoordinates F f=ᶠ[𝓝 F.parameter.val] (f ∘ realizedChart ok) ∘ T := by
  obtain ⟨p,px,_,_⟩ := physicalParameter ok (ball_subset_closedBall hz)
  let e := physicalLocalChart ok
  have ez : e z=p.val := px.symm
  have src : z∈e.source := hz
  have hp : p.val∈e.target := ez ▸ e.map_source src
  have inv : e.symm p.val=z := (congrArg e.symm ez).symm.trans (e.left_inv src)
  have hit : (patchIndex c).param p=y := by
    rw [←ey]
    change _=(patchIndex c).chart.symm (physicalMap P c z)
    rw [←px,(patchIndex c).chart_symm_param]
  let G : SurfaceFrame y := ⟨patchIndex c,p,hit⟩
  let A := G.chart ∘ F.chart.symm
  have av : A F.parameter.val=p.val := transition_value F G
  have ar : ContDiffAt ℝ n A F.parameter.val := ((chart_change_hol F G).restrict_scalars ℝ).of_le le_top
  have smooth : ContDiffAt ℝ n e z := by
    have a := ((patchCoordinates_analytic ok (ball_subset_closedBall hz)).restrict_scalars ℝ).of_le (show n≤⊤ from le_top)
    exact a.comp z ordinaryMap.contDiff.contDiffAt
  have back : ContDiffAt ℝ n e.symm p.val := by
    apply e.contDiffAt_symm (f₀':=physicalDifferential ok (ball_subset_closedBall hz)) hp
    · rw [inv]; exact physicalDerivative_correct ok (ball_subset_closedBall hz)
    · rwa [inv]
  have tap : ContDiffAt ℝ n e.symm (A F.parameter.val) := av ▸ back
  refine ⟨e.symm ∘ A,by rw [comp_apply,av,inv],tap.comp _ ar,?_⟩
  intro f
  refine (change_coordinates F G f).trans ?_
  have inn : A ⁻¹' e.target∈𝓝 F.parameter.val := ar.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (av ▸ hp))
  filter_upwards [inn] with x hx
  change f ((patchIndex c).chart.symm (A x))=f ((patchIndex c).chart.symm (e (e.symm (A x))))
  rw [e.right_inv hx]

theorem inverse_physical_transition {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) [Nonempty (patchIndex c).domain] {z : E} (hz : z∈ball (0:E) h)
    {y : Resolved} (ey : realizedChart ok z=y) (F : SurfaceFrame y) :
    ∃ T : C2 → E, T F.parameter.val=z ∧ ContDiffAt ℝ 2 T F.parameter.val ∧
      ∀ f : Resolved → ℝ, inCoordinates F f=ᶠ[𝓝 F.parameter.val] (f ∘ realizedChart ok) ∘ T :=
  inverse_physical_transition_order 2 ok hz ey F

end Ricci5.Kummer.Variational
