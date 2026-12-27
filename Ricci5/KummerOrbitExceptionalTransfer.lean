import Ricci5.KummerOrbitExceptionalDistribution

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
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}
open private pf_transform from Ricci5.KummerGlobalMongeDensity

def framePull (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y) : Two →L[ℝ] Two :=
  let G := M.atlas.frame y
  ContinuousAlternatingMap.compContinuousLinearMapCLM
    (fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val)

theorem framePull_apply {y : Resolved} (F : SurfaceFrame y) (V : Two) (v w : C2) :
    let G := M.atlas.frame y
    let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    M.framePull F V ![v,w] = V ![T v,T w] := by
  intro G T
  change V (T ∘ ![v,w]) = _
  rw [show T ∘ ![v,w] = ![T v,T w] by funext k;fin_cases k <;> rfl]

theorem framePull_test {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (hv : M.RegularTest V) :
    M.framePull F (M.atFrame V y) = V F.index F.parameter.val := by
  ext z
  have hz : z = ![z 0,z 1] := by funext k;fin_cases k <;> rfl
  rw [hz,framePull_apply]
  exact (hv.natural F _ hf (M.atlas.frame_active y) _ _).symm

def zoomPull (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] (o : C2)
    (r t : ℝ) (x : C2) : Two →L[ℝ] Two :=
  let G := M.atlas.frame (i.chart.symm (zoom o r t x))
  (liftTwo r t).comp (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (fderiv ℝ (G.chart ∘ i.chart.symm) (zoom o r t x)))

def zoomField (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] (o : C2)
    (r t : ℝ) (X : Resolved → Two) (x : C2) :=
  M.zoomPull i o r t x (X (i.chart.symm (zoom o r t x)))

variable {i : ChartIndex} [Nonempty i.domain] {o x : C2} {r t : ℝ}

theorem zoomField_frame (X : Resolved → Two) (hp : zoom o r t x ∈ i.domain) :
    let p : i.domain := ⟨zoom o r t x,hp⟩
    M.zoomField i o r t X x =
      liftTwo r t (M.framePull (i.atParam p) (X (i.param p))) := by
  intro p
  simp only [zoomField,zoomPull,ContinuousLinearMap.comp_apply,
    show i.chart.symm (zoom o r t x) = i.param p from i.chart_symm_param p]
  rw [congrArg (fun y => (M.atlas.frame y).chart) (i.chart_symm_param p)]
  rfl

theorem zoomField_test (hx : x ∈ M.zoomDomain i o r t) (hv : M.RegularTest V) :
    M.zoomField i o r t (M.atFrame V) x = zoomTest V i o r t x := by
  let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
  have act : i.param p ∈ i.active M.atlas.S := by rw [←i.chart_symm_param p];exact hx.2
  rw [zoomField_frame _ p.property,framePull_test (i.atParam p) act hv]
  rfl

theorem PointwiseSolution.zoom_coordinates (sol : M.PointwiseSolution A a K q D H u)
    (hr : 0 < r) (ht : 0 < t) (hx : x ∈ M.zoomDomain i o r t) (X : Resolved → Two) :
    let y := i.chart.symm (zoom o r t x)
    wedgeCoordinates (fun j => M.localTriple A u i o r t j x) (M.zoomField i o r t X x) =
      wedgeCoordinates (M.limitTriple A u (M.atlas.frame y)) (X y) := by
  intro y
  let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
  let F := i.atParam p
  let G := M.atlas.frame (i.param p)
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have act : i.param p ∈ i.active M.atlas.S := by rw [←i.chart_symm_param p];exact hx.2
  have eq (j) : M.localTriple A u i o r t j x = liftTwo r t (M.limitTriple A u F j) := by
    rw [localTriple,(patchLimit_frame sol.convergence i o r t x p.property).2 j,limitTriple,map_add]
    rfl
  have e := sol.natural F G act (M.atlas.frame_active _) 
  have d := pf_transform (T:=T) (e 0)
  have ne : T.toLinearMap.det ≠ 0 := left_ne_zero_of_mul (d ▸ (sol.unit F act).pos.ne')
  funext j
  rw [show y = i.param p from i.chart_symm_param p,zoomField_frame X p.property,
    wedgeCoordinates,wedgeCoordinates,eq,eq,cross_liftTwo hr ht,pf_liftTwo hr ht,
    cross_transform (T:=T) (e j) (framePull_apply F _),d,mul_left_comm (2:ℝ),
    mul_div_mul_left _ _ ne]

theorem PointwiseSolution.zoom_fundamental (sol : M.PointwiseSolution A a K q D H u)
    (hx : x ∈ M.zoomDomain i o r t) (j : Fin 3) :
    M.zoomField i o r t (fun y => M.limitTriple A u (M.atlas.frame y) j) x =
      M.localTriple A u i o r t j x := by
  let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
  let F := i.atParam p
  have act : i.param p ∈ i.active M.atlas.S := by rw [←i.chart_symm_param p];exact hx.2
  have e : M.framePull F (M.limitTriple A u (M.atlas.frame (i.param p)) j) =
      M.limitTriple A u F j := by
    ext z
    rw [show z = ![z 0,z 1] by funext k;fin_cases k <;> rfl,framePull_apply]
    exact (sol.natural F _ act (M.atlas.frame_active _) j _ _).symm
  rw [zoomField_frame _ p.property,e,localTriple,
    (patchLimit_frame sol.convergence i o r t x p.property).2 j,limitTriple,map_add]
  rfl

theorem PointwiseSolution.zoom_projected (sol : M.PointwiseSolution A a K q D H u)
    (hr : 0 < r) (ht : 0 < t) (hx : x ∈ M.zoomDomain i o r t) (b : Tip) (X : Resolved → Two) :
    M.zoomField i o r t (M.projectedField A u b X) x =
      normalPart (fun j => M.localTriple A u i o r t j x)
        (M.zoomField i o r t (M.representativeField b X) x) := by
  rw [normalPart,sol.zoom_coordinates hr ht hx]
  let y := i.chart.symm (zoom o r t x)
  let R := M.limitTriple A u (M.atlas.frame y)
  let v := wedgeCoordinates R (M.representativeField b X y)
  let T := M.zoomPull i o r t x
  have e (j) : T (R j) = M.localTriple A u i o r t j x := sol.zoom_fundamental hx j
  change T (M.representativeField b X y - (v 0 • R 0 + v 1 • R 1 + v 2 • R 2)) =
    T (M.representativeField b X y) - _
  rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul,e,e,e]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
