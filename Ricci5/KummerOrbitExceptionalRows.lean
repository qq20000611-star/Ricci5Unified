import Ricci5.KummerOrbitExceptionalSeed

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

def limitRows (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (V : WedgeTest) (y : Resolved) : Period :=
  let F := M.atlas.frame y
  fun j => framePair F (V F.index F.parameter.val) (M.limitTriple A u F j)

def correctionRows (M : IndependentMarking) (u : ℕ → SmoothPotentialTriple)
    (a : RealCovector) (y : Resolved) : Period :=
  let F := M.atlas.frame y
  fun j => framePair F (exactTest a F.index F.parameter.val) (orbitLimit u F j)

def representativeData (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (b : Tip) (v : Period) (a : RealCovector) (y : Resolved) : Period :=
  A⁻¹ *ᵥ (v - M.limitRows A u (M.exceptionalSeed b) y - M.correctionRows u a y)

theorem framePair_add {y : Resolved} (F : SurfaceFrame y) (U V W : Two) :
    framePair F (U+V) W = framePair F U W + framePair F V W := by
  unfold framePair
  rw [←add_div]
  congr 1
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
  ring

theorem framePair_swap {y : Resolved} (F : SurfaceFrame y) (U V : Two) :
    framePair F U V = framePair F V U := by rw [framePair,framePair,cross_commute]

theorem rows_expand (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (V : WedgeTest) (a : RealCovector) (y : Resolved) :
    M.limitRows A u (V + exactTest a) y =
      M.limitRows A u V y + A *ᵥ M.pairedDerivative a y + M.correctionRows u a y := by
  let F := M.atlas.frame y
  have e := M.linearRows_eq A (fun _ => a) y 0
  rw [←e]
  funext j
  simp only [limitRows,Pi.add_apply,framePair_add,limitTriple]
  rw [framePair_swap _ (exactTest a _ _),framePair_add,framePair_swap _ _ (exactTest a _ _),
    framePair_swap _ (orbitLimit _ _ _) (exactTest a _ _),←add_assoc]
  rfl

theorem representative_iff (M : IndependentMarking) {A G : Mat} (hn : A * G * Aᵀ = 1)
    (u : ℕ → SmoothPotentialTriple) (b : Tip) (v : Period) (a : RealCovector) :
    M.pairedDerivative a = M.representativeData A u b v a ↔
    ∀ y, M.limitRows A u (M.exceptionalSeed b + exactTest a) y = v := by
  have r : A * (G * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
  have inv : A⁻¹ = G * Aᵀ := Matrix.inv_eq_right_inv r
  have l : G * Aᵀ * A = 1 := mul_eq_one_comm.mp r
  constructor
  · intro eq y
    rw [rows_expand,eq,representativeData,inv,mulVec_mulVec,r,one_mulVec]
    abel
  · intro eq
    funext y
    have e := eq y
    rw [rows_expand] at e
    have f : v - M.limitRows A u (M.exceptionalSeed b) y - M.correctionRows u a y =
        A *ᵥ M.pairedDerivative a y := by rw [←e];abel
    rw [representativeData,f,inv,mulVec_mulVec,l,one_mulVec]

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

theorem PointwiseSolution.rows_frame (sol : M.PointwiseSolution A a K q D H u)
    (reg : M.RegularTest V) {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) (j : Fin 3) :
    framePair F (V F.index F.parameter.val) (M.limitTriple A u F j) = M.limitRows A u V y j := by
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have e := cross_transform (T:=T) (reg.natural F G hf hg) (sol.natural F G hf hg j)
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [e,area_jacobian F G]
  unfold T
  ring

def zoomTest (V : WedgeTest) (i : ChartIndex) (o : C2) (r t : ℝ) (z : C2) :=
  liftTwo r t (V i (zoom o r t z))

theorem PointwiseSolution.rows_zoom (sol : M.PointwiseSolution A a K q D H u)
    (reg : M.RegularTest V) (i : ChartIndex) [Nonempty i.domain] (o : C2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {z : C2} (hz : z ∈ M.zoomDomain i o r t) :
    wedgeCoordinates (fun j => M.localTriple A u i o r t j z) (zoomTest V i o r t z) =
      M.limitRows A u V (i.chart.symm (zoom o r t z)) := by
  let p : i.domain := ⟨zoom o r t z,i.chart_target ▸ hz.1⟩
  let F := i.atParam p
  have act : i.param p ∈ i.active M.atlas.S := by
    rw [←i.chart_symm_param p];exact hz.2
  have eq (j) : M.localTriple A u i o r t j z = liftTwo r t (M.limitTriple A u F j) := by
    rw [localTriple,(patchLimit_frame sol.convergence i o r t z p.property).2 j,limitTriple,map_add]
    rfl
  have d := (div_eq_iff (area_nonzero F.index)).mp (sol.gram F act 0 0)
  rw [cross_diagonal,Matrix.one_apply_eq,one_mul] at d
  funext j
  have ey : i.chart.symm (zoom o r t z) = i.param p := i.chart_symm_param p
  rw [ey,←sol.rows_frame reg F act,wedgeCoordinates,eq,eq,zoomTest,
    cross_liftTwo hr ht,pf_liftTwo hr ht,d,cross_commute]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
