import Ricci5.KummerCoulombBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Hilbert space formulation with independent scalar and triple tests. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open scoped RealInnerProductSpace

def scalarClass : Submodule ℝ (Resolved → ℝ) where
  carrier := {r | ScalarSmoothOnK3 r}
  zero_mem' := contMDiff_const
  add_mem' := fun {_ _} ha hb => ContMDiff.add ha hb
  smul_mem' := fun c _ ha => (contMDiff_const (c:=c)).mul ha

def asProbe (r : scalarClass) : Probe := ⟨r.val,r.property⟩
abbrev jointClass := (↥scalarClass × ↥rowClass)

def gaugeLinear (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (j : Probe) :
    scalarClass →ₗ[ℝ] C(Resolved,ℝ) where
  toFun r := ⟨M.gaugeB g (asProbe r) j,M.gaugeB_cont h g _ _⟩
  map_add' a b := by
    ext y
    let F := M.atlas.frame y
    let V := M.dualFlux g (scalarDifferential M.atlas j.val) y
    have d : chartTest M.atlas (a+b : scalarClass).val y =
        chartTest M.atlas a.val y + chartTest M.atlas b.val y := by
      change fderiv ℝ (inCoordinates F a.val + inCoordinates F b.val) F.parameter.val = _
      exact fderiv_add ((smooth_inCoordinates (asProbe a).property F).differentiableAt (by simp))
        ((smooth_inCoordinates (asProbe b).property F).differentiableAt (by simp))
    exact DFunLike.congr_fun d (realFrame F V)
  map_smul' c a := by
    ext y
    let F := M.atlas.frame y
    let V := M.dualFlux g (scalarDifferential M.atlas j.val) y
    have d : chartTest M.atlas (c • a : scalarClass).val y =
        c • chartTest M.atlas a.val y := by
      change fderiv ℝ (c • inCoordinates F a.val) F.parameter.val = _
      exact fderiv_const_smul ((smooth_inCoordinates (asProbe a).property F).differentiableAt (by simp)) c
    exact DFunLike.congr_fun d (realFrame F V)

def jointLinear (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (j : Probe) :
    jointClass →ₗ[ℝ] C(Resolved,ℝ) :=
  (M.gaugeLinear h g j).coprod (M.probeLinear j)

def coupledLinear (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (S : Finset Probe) : jointClass →ₗ[ℝ] ProbeSpace S where
  toFun f := WithLp.toLp 2 fun j : ↥S => ContinuousMap.toLp 2 flatMeasure ℝ (M.jointLinear h g j.val f)
  map_add' f w := by
    ext j : 1
    change ContinuousMap.toLp 2 flatMeasure ℝ (M.jointLinear h g j.val (f+w)) =
      ContinuousMap.toLp 2 flatMeasure ℝ (M.jointLinear h g j.val f) +
        ContinuousMap.toLp 2 flatMeasure ℝ (M.jointLinear h g j.val w)
    rw [map_add,map_add]
  map_smul' c f := by
    ext j : 1
    change ContinuousMap.toLp 2 flatMeasure ℝ (M.jointLinear h g j.val (c • f)) =
      c • ContinuousMap.toLp 2 flatMeasure ℝ (M.jointLinear h g j.val f)
    rw [map_smul,map_smul]

theorem coupledLinear_sq (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (S : Finset Probe) (f : jointClass) :
    ‖M.coupledLinear h g S f‖^2 =
      ∑ j ∈ S, ∫ y, (M.jointTest g (asProbe f.1) f.2.val j y)^2 ∂flatMeasure := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,←Finset.sum_attach S,Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro j _
  let F := M.jointLinear h g j.val f
  change ⟪ContinuousMap.toLp 2 flatMeasure ℝ F,ContinuousMap.toLp 2 flatMeasure ℝ F⟫ =
    ∫ y, (F y)^2 ∂flatMeasure
  rw [ContinuousMap.inner_toLp]
  simp [sq]


theorem joint_lift (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {u : Resolved → Period} (hu : SmoothRows u) (hm : moment u = 0) :
    ∃ (S : Finset Probe) (w : ProbeSpace S), ∀ v : jointClass,
      ⟪w,M.coupledLinear h g S v⟫ = sourceLinear hu v.2 := by
  obtain ⟨S,D,hc,bd⟩ := M.joint_functional_bound h g gap hu hm
  let L : jointClass →ₗ[ℝ] ℝ := (sourceLinear hu).comp (LinearMap.snd ℝ _ _)
  have bound (v : jointClass) : (L v)^2 ≤ D^2 * ‖M.coupledLinear h g S v‖^2 := by
    rw [M.coupledLinear_sq]
    exact bd (asProbe v.1) v.2.val (row_class_smooth v.2)
  obtain ⟨w,_,hw⟩ := hilbert_lift_functional _ L hc bound
  exact ⟨S,w,hw⟩

end Ricci5.Kummer.Forms.IndependentMarking
