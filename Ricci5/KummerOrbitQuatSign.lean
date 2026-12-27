import Ricci5.KummerOrbitQuatDilation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def limitSign (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (y : Resolved) := wedgeSign (M.limitTriple A u (M.atlas.frame y))

variable {M : IndependentMarking} {A : Mat} {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple}

theorem PointwiseSolution.sign_frame (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    wedgeSign (M.limitTriple A u F) = M.limitSign A u y := by
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  exact (sol.unit F hf).sign_pull (sol.unit G hg)
    (D:=fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val) (sol.natural F G hf hg)

theorem PointwiseSolution.sign_scaled (sol : M.PointwiseSolution A a K q D H u)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {x : C2} (hx : x ∈ M.zoomDomain i o r t) :
    wedgeSign (fun j => M.localTriple A u i o r t j x) =
      M.limitSign A u (i.chart.symm (zoom o r t x)) := by
  let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
  have act : i.param p ∈ i.active M.atlas.S := by
    rw [←i.chart_symm_param p]; exact hx.2
  refine (sol.metric_dilation i o hr ht hx).1.trans ((sol.sign_frame (i.atParam p) act).trans ?_)
  rw [←i.chart_symm_param p]

theorem PointwiseSolution.sign_local (sol : M.PointwiseSolution A a K q D H u) :
    IsLocallyConstant (M.limitSign A u) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨i,inst,o,r,t,e,hr,ht,dom,reg,eq⟩ := sol.classical y
  let B := fun z j => M.localTriple A u i o r t j z
  have h0 : (0:C2) ∈ ball (0:C2) (1/2) := mem_ball_self (by norm_num)
  have sub : ball (0:C2) (1/2) ⊆ M.zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  have s : ∀ᶠ z in 𝓝 (0:C2), wedgeSign (B z) = wedgeSign (B 0) :=
    sign_locally_constant (B:=B) (fun j => (reg j).contDiffAt (isOpen_ball.mem_nhds h0))
      (unitWedge_of_gram i (eq 0 h0).2)
  have ho : o ∈ i.chart.target := by
    simpa [zoom] using (show zoom o r t 0 ∈ i.chart.target from (sub h0).1)
  have hy : y ∈ i.chart.source := e ▸ i.chart.map_target ho
  let f := fun z => stretchMap r⁻¹ t⁻¹ (i.chart z - o)
  have cf : ContinuousAt f y :=
    (stretchMap _ _).continuous.continuousAt.comp
      ((i.chart.continuousAt hy).sub continuousAt_const)
  have fy : f y = 0 := by simp [f,←e,i.chart.right_inv ho]
  have tf : Tendsto f (𝓝 y) (𝓝 0) := fy ▸ cf.tendsto
  filter_upwards [tf.eventually s,tf.eventually (isOpen_ball.eventually_mem h0),
    i.chart.open_source.eventually_mem hy] with z hz hb hs
  have inv (v : C2) : stretchMap r t (stretchMap r⁻¹ t⁻¹ v) = v := by
    change (r • r⁻¹ • v.1,t • t⁻¹ • v.2) = v
    rw [smul_inv_smul₀ hr.ne',smul_inv_smul₀ ht.ne']
  have h1 := (sol.sign_scaled i o hr ht (sub hb)).symm.trans
    (hz.trans (sol.sign_scaled i o hr ht (sub h0)))
  simpa only [f,zoom,inv,add_sub_cancel,map_zero,add_zero,i.chart.left_inv hs,e] using h1

theorem PointwiseSolution.sign_global (sol : M.PointwiseSolution A a K q D H u)
    {y z : Resolved} (F : SurfaceFrame y) (G : SurfaceFrame z)
    (hf : y ∈ F.index.active M.atlas.S) (hg : z ∈ G.index.active M.atlas.S) :
    wedgeSign (M.limitTriple A u F) = wedgeSign (M.limitTriple A u G) := by
  rw [sol.sign_frame F hf,sol.sign_frame G hg]
  exact sol.sign_local.apply_eq_of_preconnectedSpace y z

end Ricci5.Kummer.Forms.IndependentMarking
