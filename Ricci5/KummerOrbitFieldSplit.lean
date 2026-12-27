import Ricci5.KummerOrbitFieldFrames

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

set_option synthInstance.maxHeartbeats 500000
local instance instFieldSplitTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}
  {R K q D H : ℝ} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {g : GaugeMetric} {Z : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

theorem GlobalModeData.normal_local (data : M.GlobalModeData A u g Z P Q) (b : Tip) :
    M.LocalModeField (M.projectedField A u b (Z b)) := by
  intro y
  obtain ⟨s,Γ,F,hy,h,_⟩ := data.atlas y
  exact ⟨s,hy,h.active,_,h.projected b⟩

theorem GlobalModeData.actual_split (data : M.GlobalModeData A u g Z P Q)
    {a : ℝ} (sol : M.PointwiseSolution A a K q D H u) (b : Tip) (y : Resolved) :
    M.inAtlas (P b) y = M.inAtlas (Q b) y +
      tripleMap (M.limitTriple A u (M.atlas.frame y)) (M.seedMoment A u b) := by
  obtain ⟨s,Γ,F,hy,h,_⟩ := data.atlas y
  let T := (s.basis hy).trans (realFrame (M.atlas.frame y))
  have a (v w) : M.inAtlas (P b) y ![T v,T w] = s.full M A u F b (s.coord y) ![v,w] := by
    rw [←(data.full b).read_at s (h.lift b) hy,s.read_apply _ _ hy]
    rfl
  have c (v w) : M.inAtlas (Q b) y ![T v,T w] = F b (s.coord y) ![v,w] := by
    rw [←(data.projected b).read_at s (h.projected b) hy,s.read_apply _ _ hy]
    rfl
  have e (j) (v w) : M.limitTriple A u (M.atlas.frame y) j ![T v,T w] =
      s.triple M A u (s.coord y) j ![v,w] := by
    rw [ModeSite.triple,←sol.zoom_fundamental (h.active hy.2) j]
    exact (s.read_apply M (fun z => M.limitTriple A u (M.atlas.frame z) j) hy v w).symm
  ext z
  rw [show z = ![T (T.symm (z 0)),T (T.symm (z 1))] by
    simp only [ContinuousLinearEquiv.apply_symm_apply];funext i;fin_cases i <;> rfl]
  simp only [a,ModeSite.full,restoredForm,Pi.add_apply,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,c,e]

theorem PointwiseSolution.positive_cost (sol : M.PointwiseSolution A (R^8) K q D H u)
    (hr : 0 < R) (r : M.Realizes p σ) (d : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (small : |K * gain (R^8)| ≤ 1/8) (y : Resolved) (v : Period) :
    let F := M.atlas.frame y
    M.formEnergy F (tripleMap (M.limitTriple A u F) v) ≤ 8 * rowSquare v := by
  intro F
  let B := M.limitTriple A u F
  let V := tripleMap B v
  have rows : (fun j => framePair F V (B j)) = v := by
    funext j
    rw [framePair_swap,framePair_triple]
    have g : (fun k => framePair F (B j) (B k)) = (1:Mat) j :=
      funext fun k => sol.gram F (M.atlas.frame_active y) j k
    rw [g,dotProduct_comm]
    exact congrFun (one_mulVec v) j
  have sq : framePair F V V = rowSquare v := by
    change framePair F V (tripleMap B v) = _
    rw [framePair_triple,rows]; rfl
  have k : 7 * M.formEnergy F V + 8 * framePair F V V ≤
      64 * rowSquare (fun j => framePair F V (B j)) := sol.form_coercive hr r d hn small y V
  rw [sq,rows] at k
  change M.formEnergy F V ≤ 8 * rowSquare v
  linarith only [k]

end Ricci5.Kummer.Forms.IndependentMarking
