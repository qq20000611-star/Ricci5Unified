import Ricci5.KummerOrbitExceptionalGlobalForm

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
open Metric

open QuatCalc
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {s : ModeSite} {y : Resolved}

def globalModeTensor (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (Ω : GlobalModeForm) (j : Fin 3) (y : Resolved) (v w : RTangent y) : ℝ :=
  Ω y ![M.limitOperator A u j y v,w]

def ModeSite.triple (s : ModeSite) (M : IndependentMarking) (A : Mat)
    (u : ℕ → SmoothPotentialTriple) (x : C2) (j : Fin 3) :=
  M.localTriple A u s.i s.o s.r s.t j x

def ModeSite.active (s : ModeSite) (M : IndependentMarking) :=
  modeBall ⊆ M.zoomDomain s.i s.o s.r s.t

theorem ModeSite.operator (active : s.active M) (sol : M.PointwiseSolution A a K q D H u)
    (hy : y ∈ s.region) (hw : UnitWedge (s.triple M A u (s.coord y))) (j : Fin 3) (v : C2) :
    M.limitOperator A u j y (s.basis hy v) =
      s.basis hy (quatField (s.triple M A u (s.coord y)) j v) := by
  let G := M.atlas.frame y
  let T := ((s.basis hy).trans (realFrame G)).toContinuousLinearMap
  let B := s.triple M A u (s.coord y)
  let C := M.limitTriple A u G
  have k : UnitWedge C := sol.unit G (M.atlas.frame_active y)
  have e (i : Fin 3) (v w : C2) : B i ![v,w] = C i ![T v,T w] := by
    change M.localTriple A u s.i s.o s.r s.t i (s.coord y) ![v,w] = _
    rw [←sol.zoom_fundamental (active hy.2) i]
    exact s.read_apply M (fun z => M.limitTriple A u (M.atlas.frame z) i) hy v w
  apply (realFrame G).injective
  rw [sol.surface_operator G (M.atlas.frame_active y)]
  change quatField C j (T v) = T (quatField B j v)
  rw [k.quatField_eq,show quatField B = hw.quat from hw.quatField_eq]
  exact (hw.quat_pull k e j v).symm

theorem ModeSite.tensor (active : s.active M) (sol : M.PointwiseSolution A a K q D H u)
    {Ω : GlobalModeForm} {F : C2 → Two} (hy : y ∈ s.region)
    (hw : UnitWedge (s.triple M A u (s.coord y))) (eq : Ω y = s.atTangent F hy)
    (j : Fin 3) (v w : C2) :
    M.globalModeTensor A u Ω j y (s.basis hy v) (s.basis hy w) =
      Mode.tensor (s.triple M A u) F j (s.coord y) v w := by
  rw [globalModeTensor,eq,ModeSite.operator active sol hy hw]
  let z := quatField (s.triple M A u (s.coord y)) j v
  change F (s.coord y) ((s.basis hy).symm ∘ ![s.basis hy z,s.basis hy w]) = F (s.coord y) ![z,w]
  congr 1
  funext i
  fin_cases i <;> simp

end Ricci5.Kummer.Forms.IndependentMarking
