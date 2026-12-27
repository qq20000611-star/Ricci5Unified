import Ricci5.KummerOrbitExceptionalSolution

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

theorem weakOrthogonal.smul {X : Resolved → Two} (hx : M.weakOrthogonal X V) (c : ℝ) :
    M.weakOrthogonal (c • X) V := by
  have eq {y} (F : SurfaceFrame y) (U W : Two) : framePair F (c • U) W = c * framePair F U W := by
    unfold framePair
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    ring
  simp only [weakOrthogonal,Pi.smul_apply,eq] at *
  exact ⟨hx.1.const_mul c,by rw [integral_const_mul,hx.2,mul_zero]⟩

theorem PointwiseSolution.fundamental_stokes (sol : M.PointwiseSolution A a K q D H u)
    (j : Fin 3) {w : RealCovector} (hw : SmoothCovector w) :
    M.weakOrthogonal (fun y => M.limitTriple A u (M.atlas.frame y) j) (exactTest w) := by
  have base : M.weakOrthogonal (M.atFrame (M.markedTest (axis (A j)))) (exactTest w) := by
    simp only [weakOrthogonal,atFrame,framePair_swap _ (markedTest _ _ _ _)]
    exact ⟨(M.wedgeMoment_continuous hw (e:=axis (A j)) rfl).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),M.integral_wedgeMoment hw (e:=axis (A j)) rfl⟩
  have corr : M.weakOrthogonal (fun y => M.atlasLimit u y j) (exactTest w) :=
    sol.energy.closed j w hw
  exact base.add corr

def projectedField (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (b : Tip) (X : Resolved → Two) (y : Resolved) :=
  normalPart (M.limitTriple A u (M.atlas.frame y)) (M.representativeField b X y)

theorem WeakRepresentative.coordinates {g : GaugeMetric} {b : Tip} {X : Resolved → Two}
    (rep : M.WeakRepresentative A u g b X) (sol : M.PointwiseSolution A a K q D H u) :
    ∀ᵐ y ∂flatMeasure, wedgeCoordinates (M.limitTriple A u (M.atlas.frame y))
      (M.representativeField b X y) = M.seedMoment A u b := by
  filter_upwards [rep.equation] with y hy
  let F := M.atlas.frame y
  have d := (div_eq_iff (area_nonzero F.index)).mp (sol.gram F (M.atlas.frame_active y) 0 0)
  rw [cross_diagonal,Matrix.one_apply_eq,one_mul] at d
  funext j
  rw [wedgeCoordinates,←hy j,framePair,cross_commute]
  exact congrArg (fun t => formPfCross (M.representativeField b X y)
    (M.limitTriple A u F j) / t) d

theorem WeakRepresentative.projected_closed {g : GaugeMetric} {b : Tip} {X : Resolved → Two}
    (rep : M.WeakRepresentative A u g b X) (sol : M.PointwiseSolution A a K q D H u)
    (w : RealCovector) (hw : SmoothCovector w) :
    M.weakOrthogonal (M.projectedField A u b X) (exactTest w) := by
  let v := M.seedMoment A u b
  have c (j) := (sol.fundamental_stokes j hw).smul (v j)
  have z := (rep.closed w hw).add ((((c 0).add (c 1)).add (c 2)).smul (-1))
  let f (Y : Resolved → Two) := fun y => framePair (M.atlas.frame y) (Y y) (M.atFrame (exactTest w) y)
  let Y := fun y => M.representativeField b X y - tripleMap (M.limitTriple A u (M.atlas.frame y)) v
  have zy : Integrable (f Y) flatMeasure ∧ (∫ y, f Y y ∂flatMeasure) = 0 := by
    rw [neg_one_smul,←sub_eq_add_neg] at z
    exact z
  have eq : f (M.projectedField A u b X) =ᵐ[flatMeasure] f Y := by
    filter_upwards [rep.coordinates sol] with y hy
    simp only [f,projectedField,normalPart,hy,Y,v]
  exact ⟨zy.1.congr eq.symm,(integral_congr_ae eq).trans zy.2⟩

end Ricci5.Kummer.Forms.IndependentMarking
