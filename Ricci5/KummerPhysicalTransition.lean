import Ricci5.KummerPhysicalEnergyComparison
import Ricci5.KummerChartSegment

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The derivative of the transition between two physical charts is
measured in the same Kummer metric on both sides, including at the bolt. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration FibreWeight

def physicalDifferential {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) : E ≃L[ℝ] C2 := by
  let D := fderiv ℂ (patchCoordinates P c) (ordinaryMap x)
  have sur : Surjective D := patch_derivative_surjective ok hx
  have inj : Injective D := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mpr sur
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  exact ordinaryMap.trans (A.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

theorem physicalDerivative_apply {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) (v : E) :
    physicalDifferential ok hx v=fderiv ℂ (patchCoordinates P c) (ordinaryMap x) (ordinaryMap v) := rfl

theorem physicalDerivative_correct {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) :
    HasFDerivAt (physicalLocalChart ok) (physicalDifferential ok hx : E →L[ℝ] C2) x :=
  (((patchCoordinates_analytic ok hx).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp x ordinaryMap.hasFDerivAt

def realizedChart {P : BackgroundScale} {c : LocalPatch} {h : ℝ} (ok : Admissible P h c)
    [Nonempty (patchIndex c).domain] : OpenPartialHomeomorph E Resolved :=
  (physicalLocalChart ok).trans (patchIndex c).chart.symm

theorem physicalParameter {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) :
    ∃ p : (patchIndex c).domain, p.val=physicalMap P c x ∧
      AtCoordinate P ((patchIndex c).param p) x c ∧ (patchIndex c).param p∈(patchIndex c).active P.S := by
  obtain ⟨y,coord,_⟩ := scalar_row_sample P 0 (f:=fun _ => 0) contMDiff_const ok hx
  obtain ⟨p,eqn,pos,active⟩ := param_of_coordinate ok hx coord
  exact ⟨p,pos.symm,eqn ▸ coord,eqn ▸ active⟩

theorem realized_point {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) [Nonempty (patchIndex c).domain] {x : E} (hx : x∈closedBall (0:E) h) :
    AtCoordinate P (realizedChart ok x) x c := by
  obtain ⟨p,val,atp,_⟩ := physicalParameter ok hx
  change AtCoordinate P ((patchIndex c).chart.symm (physicalMap P c x)) x c
  rwa [←val,(patchIndex c).chart_symm_param]

theorem realized_source {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) [Nonempty (patchIndex c).domain] : (realizedChart ok).source=ball (0:E) h := by
  ext x
  change (x∈ball (0:E) h ∧ physicalMap P c x∈(patchIndex c).chart.target) ↔ _
  refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
  obtain ⟨p,val,_,_⟩ := physicalParameter ok (ball_subset_closedBall hx)
  rw [(patchIndex c).chart_target,←val]; exact p.property

private theorem chart_transition_smooth {y : Resolved} (F G : SurfaceFrame y) :
    DifferentiableAt ℂ (G.chart ∘ F.chart.symm) F.parameter.val := by
  have hi := F.chart.map_source F.in_source
  have hj : F.chart.symm (F.chart y)∈G.chart.source := by rw [F.chart.left_inv F.in_source]; exact G.in_source
  have hh := (atlas_change_analytic F.mem_atlas G.mem_atlas hi hj).differentiableAt (by simp)
  rwa [F.value] at hh

theorem transition_derivative_bound :
    ∃ K : ℝ, 1≤K ∧ ∀ {P : BackgroundScale}, P.a≤1 → P.a^2≤P.S → seedError P≤1/2 →
      ∀ {c d : LocalPatch} {h r : ℝ}, h≤1 → r≤1 → ∀ (oc : Admissible P h c) (od : Admissible P r d),
      ∀ [Nonempty (patchIndex c).domain] [Nonempty (patchIndex d).domain],
      ∀ x∈closedBall (0:E) h, ∀ z∈ball (0:E) r, realizedChart oc x=realizedChart od z →
      ∃ D : E →L[ℝ] E, HasFDerivAt ((realizedChart od).symm ∘ realizedChart oc) D x ∧
        ∀ v, P.a^46*‖D v‖≤K*‖v‖ := by
  obtain ⟨C,one,estimate⟩ := all_chart_energy_bounds
  let U := ‖ordinaryMap.toContinuousLinearMap‖
  let V := ‖ordinaryMap.symm.toContinuousLinearMap‖
  let K := max 1 (V*C*U)
  refine ⟨K,le_max_left _ _,?_⟩
  intro P ha hs small c d h r h1 r1 oc od nc nd x hx z hz same
  have hz' := ball_subset_closedBall hz
  obtain ⟨p,px,_,act₁⟩ := physicalParameter oc hx
  obtain ⟨q,qz,_,act₂⟩ := physicalParameter od hz'
  have hit₁ : (patchIndex c).param p=realizedChart oc x := by
    change _=(patchIndex c).chart.symm (physicalMap P c x)
    rw [←px,(patchIndex c).chart_symm_param]
  have hit₂ : (patchIndex d).param q=realizedChart oc x := by
    rw [same]
    change _=(patchIndex d).chart.symm (physicalMap P d z)
    rw [←qz,(patchIndex d).chart_symm_param]
  let F : SurfaceFrame (realizedChart oc x) := ⟨patchIndex c,p,hit₁⟩
  let G : SurfaceFrame (realizedChart oc x) := ⟨patchIndex d,q,hit₂⟩
  let A := physicalDifferential oc hx
  let B := physicalDifferential od hz'
  let Vc := physicalLocalChart oc
  let Vd := physicalLocalChart od
  let T := G.chart ∘ F.chart.symm
  let J := fderiv ℂ T p.val
  let D := B.symm.toContinuousLinearMap.comp ((J.restrictScalars ℝ).comp A.toContinuousLinearMap)
  have cg := chart_transition_smooth F G
  have atT : T p.val=q.val := by
    change G.chart (F.chart.symm F.parameter.val)=G.parameter.val
    rw [←F.value,F.chart.left_inv F.in_source,G.value]
  have out : Vc x=p.val := px.symm
  have out' : Vd z=q.val := qz.symm
  have bz : z∈Vd.source := hz
  have bq : q.val∈Vd.target := out' ▸ Vd.map_source bz
  have inv : Vd.symm q.val=z := out' ▸ Vd.left_inv bz
  have deriv : HasFDerivAt Vd.symm (B.symm : C2 →L[ℝ] E) q.val := by
    apply Vd.hasFDerivAt_symm bq
    rw [inv]; exact physicalDerivative_correct od hz'
  have tm : HasFDerivAt T (J.restrictScalars ℝ) (Vc x) := out ▸ cg.hasFDerivAt.restrictScalars ℝ
  have ti : HasFDerivAt Vd.symm (B.symm : C2 →L[ℝ] E) (T (Vc x)) := by rwa [out,atT]
  refine ⟨D,ti.comp x (tm.comp x (physicalDerivative_correct oc hx)),?_⟩
  intro v
  let w := D v
  let t := F.components.symm (A v)
  have e₂ : B w=J (A v) := B.apply_symm_apply _
  have convert₂ : G.components t=B w := by
    rw [e₂,F.components_change G,F.components.apply_symm_apply]
  have acF : realizedChart oc x∈F.index.active P.S := by
    change realizedChart oc x∈(patchIndex c).active P.S
    rwa [←hit₁]
  have acG : realizedChart oc x∈G.index.active P.S := by
    change realizedChart oc x∈(patchIndex d).active P.S
    rwa [←hit₂]
  have tanF := coordinateEnergy_intrinsic (P:=P) F rfl px.symm acF (ordinaryMap v)
  have tanG := coordinateEnergy_intrinsic (P:=P) G rfl qz.symm acG (ordinaryMap w)
  change P.energy (realizedChart oc x) t=coordinateEnergy P c x (ordinaryMap v) at tanF
  change P.energy (realizedChart oc x) (G.components.symm (B w))=coordinateEnergy P d z (ordinaryMap w) at tanG
  rw [←convert₂,G.components.symm_apply_apply] at tanG
  have upper := (estimate ha hs small h1 oc x hx (ordinaryMap v)).1
  have lower := (estimate ha hs small r1 od z hz' (ordinaryMap w)).2
  rw [←tanF] at upper
  rw [←tanG] at lower
  have bd := transition_speed_of_energy P.ha.le (zero_le_one.trans one) (norm_nonneg _) (norm_nonneg _) upper lower
  have vu : ‖ordinaryMap v‖≤U*‖v‖ := ordinaryMap.toContinuousLinearMap.le_opNorm v
  have wv : ‖w‖≤V*‖ordinaryMap w‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      ordinaryMap.symm.toContinuousLinearMap.le_opNorm (ordinaryMap w)
  have nv : 0≤V := norm_nonneg _
  have nC : 0≤C := zero_le_one.trans one
  calc
    _ ≤ P.a^46*(V*‖ordinaryMap w‖) := mul_le_mul_of_nonneg_left wv (pow_nonneg P.ha.le _)
    _ = V*(P.a^46*‖ordinaryMap w‖) := by ring
    _ ≤ V*(C*(U*‖v‖)) := mul_le_mul_of_nonneg_left (bd.trans (mul_le_mul_of_nonneg_left vu nC)) nv
    _ = (V*C*U)*‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end Ricci5.Kummer.Variational
