import Ricci5.KummerOrbitPrescribedRows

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

def capSymbol : ChartTriple →L[ℝ] WedgeRows :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap {
    toFun := fun B => LinearMap.toContinuousLinearMap {
      toFun := fun D k => 2 * formPfCross D (B k)
      map_add' := by
        intro D Y;funext k
        simp only [Pi.add_apply,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply];ring
      map_smul' := by
        intro c D;funext k
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,formPfCross,formPf,pf,
          ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply];ring }
    map_add' := by
      intro B Y;ext D k
      change 2 * formPfCross D (B k + Y k) = 2 * formPfCross D (B k) + 2 * formPfCross D (Y k)
      simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply];ring
    map_smul' := by
      intro c B;ext D k
      change 2 * formPfCross D (c • B k) = c * (2 * formPfCross D (B k))
      simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply,smul_eq_mul];ring }

def capFrameSet (G : ℝ) : Set ChartTriple :=
  closedBall 0 G ∩ {B | ∀ v : Period, (v ⬝ᵥ v)/8 ≤ formPf (tripleMap B v)}

theorem cap_frame_compact (G : ℝ) : IsCompact (capFrameSet G) := by
  let _ := two_finite
  apply (isCompact_closedBall (0:ChartTriple) G).inter_right
  rw [show {B : ChartTriple | ∀ v : Period, (v ⬝ᵥ v)/8 ≤ formPf (tripleMap B v)} =
    ⋂ v : Period, {B : ChartTriple | (v ⬝ᵥ v)/8 ≤ formPf (tripleMap B v)} by ext;simp]
  apply isClosed_iInter
  intro v
  have ct : Continuous (fun B : ChartTriple => tripleMap B v) := by
    change Continuous (fun B : ChartTriple => v 0 • B 0 + v 1 • B 1 + v 2 • B 2)
    fun_prop
  exact isClosed_le continuous_const (pf_continuous.comp ct)

theorem cap_symbol_kernel {G : ℝ} {B : ChartTriple} (hb : B ∈ capFrameSet G) :
    negativeKernel (capSymbol B) := by
  intro D eq ne
  have pos (v : Period) (hv : v ≠ 0) : 0 < formPf (tripleMap B v) := by
    have e : 0 < v ⬝ᵥ v := by simpa using (dotProduct_self_star_pos_iff.mpr hv)
    exact (div_pos e (by norm_num)).trans_le (hb.2 v)
  have orth (k) : formPfCross D (B k) = 0 :=
    (mul_eq_zero.mp (show 2 * formPfCross D (B k) = 0 from congrFun eq k)).resolve_left (by norm_num)
  refine negative_complement _ pos (fun v => ?_) ne
  simp [cross_linear,orth]

theorem frame_quadratic {B : ChartTriple} {Q : Mat}
    (eq : ∀ i j, 2 * formPfCross (B j) (B i) = Q i j) (v : Period) :
    4 * formPf (tripleMap B v) = (Q *ᵥ v) ⬝ᵥ v := by
  have row (k) : 2 * formPfCross (tripleMap B v) (B k) = (Q *ᵥ v) k := by
    rw [cross_commute,cross_linear]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,←eq,cross_commute (B k)]
    ring
  rw [show (4:ℝ)=2*2 by norm_num,mul_assoc,←cross_diagonal,cross_linear,dotProduct,Fin.sum_univ_three]
  linear_combination v 0 * row 0 + v 1 * row 1 + v 2 * row 2

end Ricci5.Kummer.Forms.IndependentMarking
