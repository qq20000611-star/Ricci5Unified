import Ricci5.KummerOrbitMetricOrthogonal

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


def canonicalVolume (B : ChartTriple) := (pfGram B).det ^ (1/3:ℝ)

def canonicalFrame (B : ChartTriple) : ChartTriple := fun i =>
  Real.sqrt (canonicalVolume B / formPf (orthFrame B i)) • orthFrame B i

def canonicalMetric (B : ChartTriple) := tripleMetric (canonicalFrame B)

variable {B : ChartTriple}

theorem DefiniteFrame.volume_pos (h : DefiniteFrame B) : 0 < canonicalVolume B :=
  Real.rpow_pos_of_pos h.det_pos _

theorem DefiniteFrame.volume_cube (h : DefiniteFrame B) :
    canonicalVolume B ^ 3 = (pfGram B).det := by
  rw [canonicalVolume,←Real.rpow_mul_natCast h.det_pos.le]
  norm_num

theorem cross_scale (X Y : Two) (c d : ℝ) :
    formPfCross (c • X) (d • Y) = c * (d * formPfCross X Y) := by
  rw [←crossFunctional_apply,map_smul,smul_eq_mul,crossFunctional_apply,cross_commute,
    ←crossFunctional_apply,map_smul,smul_eq_mul,crossFunctional_apply,cross_commute]

theorem DefiniteFrame.normal_pf (h : DefiniteFrame B) (i : Fin 3) :
    formPf (canonicalFrame B i) = canonicalVolume B := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [←cross_diagonal,canonicalFrame,cross_scale,cross_diagonal,←mul_assoc,←sq,
    Real.sq_sqrt (div_pos h.volume_pos (h i)).le,mul_left_comm,div_mul_cancel₀ _ (h i).ne']

theorem DefiniteFrame.normal_unit (h : DefiniteFrame B) : UnitWedge (canonicalFrame B) := by
  refine ⟨(h.normal_pf 0).symm ▸ h.volume_pos,fun i => (h.normal_pf i).trans (h.normal_pf 0).symm,?_⟩
  intro i j e
  rw [canonicalFrame,canonicalFrame,cross_scale,h.orth i j e,mul_zero,mul_zero]

theorem DefiniteFrame.metric_spec (h : DefiniteFrame B) :
    (∀ x y, canonicalMetric B x y = canonicalMetric B y x) ∧
    (∀ x ≠ 0, 0 < canonicalMetric B x x) ∧
    (LinearMap.BilinForm.toMatrix tangentBasis (canonicalMetric B)).det = canonicalVolume B ^ 2 := by
  refine ⟨h.normal_unit.symmetric,fun _ hx => h.normal_unit.positive hx,?_⟩
  rw [canonicalMetric,h.normal_unit.metric_det,h.normal_pf]

theorem UnitWedge.volume_eq (h : UnitWedge B) : canonicalVolume B = formPf (B 0) := by
  have a := h.definite.det_eq
  rw [h.orthFrame_eq,Fin.prod_univ_three,h.equal 1,h.equal 2,←sq,←pow_succ] at a
  rw [canonicalVolume,a,←Real.rpow_natCast_mul h.pos.le]
  norm_num

theorem UnitWedge.normal_eq (h : UnitWedge B) : canonicalFrame B = B := by
  funext i
  rw [canonicalFrame,h.orthFrame_eq,h.volume_eq,h.equal i,div_self h.pos.ne',Real.sqrt_one,one_smul]

theorem UnitWedge.canonical_eq (h : UnitWedge B) : canonicalMetric B = tripleMetric B := by
  rw [canonicalMetric,h.normal_eq]


open private pf_transform from Ricci5.KummerGlobalMongeDensity

def PullsTwo (D : C2 →L[ℝ] C2) (X Y : Two) :=
  ∀ v w, X ![v,w] = Y ![D v,D w]

variable {D : C2 →L[ℝ] C2} {C : ChartTriple}

theorem PullsTwo.remove {U V X Y : Two} (hx : PullsTwo D U X) (hy : PullsTwo D V Y)
    (hd : D.toLinearMap.det ≠ 0) : PullsTwo D (removeSlot U V) (removeSlot X Y) := by
  intro v w
  simp only [removeSlot,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,hx v w,
    hy v w,cross_transform hy hx,pf_transform hx]
  rw [mul_left_comm (2:ℝ) D.toLinearMap.det,mul_div_mul_left _ _ hd]

theorem orth_pull (hd : D.toLinearMap.det ≠ 0) (e : ∀ i, PullsTwo D (B i) (C i)) :
    ∀ i, PullsTwo D (orthFrame B i) (orthFrame C i) := by
  intro i
  fin_cases i
  · exact e 0
  · exact (e 0).remove (e 1) hd
  · exact ((e 0).remove (e 1) hd).remove ((e 0).remove (e 2) hd) hd

theorem DefiniteFrame.pull (h : DefiniteFrame C) (hd : 0 < D.toLinearMap.det)
    (e : ∀ i, PullsTwo D (B i) (C i)) : DefiniteFrame B := by
  intro i
  rw [pf_transform (orth_pull hd.ne' e i)]
  exact mul_pos hd (h i)

theorem DefiniteFrame.volume_pull (h : DefiniteFrame C) (hd : 0 < D.toLinearMap.det)
    (e : ∀ i, PullsTwo D (B i) (C i)) :
    canonicalVolume B = D.toLinearMap.det * canonicalVolume C := by
  have a : pfGram B = D.toLinearMap.det • pfGram C := by
    ext i j
    simp only [pfGram,Matrix.smul_apply,smul_eq_mul,cross_transform (e i) (e j),mul_div_assoc]
  rw [canonicalVolume,a,det_smul,Fintype.card_fin,Real.mul_rpow (by positivity) h.det_pos.le,
    ←Real.rpow_natCast_mul hd.le]
  norm_num [canonicalVolume]

theorem DefiniteFrame.metric_pull (h : DefiniteFrame C) (hd : 0 < D.toLinearMap.det)
    (e : ∀ i, PullsTwo D (B i) (C i)) (v w : C2) :
    canonicalMetric B v w = canonicalMetric C (D v) (D w) := by
  apply (h.pull hd e).normal_unit.pull h.normal_unit (D:=D) _ v w
  intro i x y
  simp only [canonicalFrame,ContinuousAlternatingMap.smul_apply,orth_pull hd.ne' e i x y,
    h.volume_pull hd e,pf_transform (orth_pull hd.ne' e i),mul_div_mul_left _ _ hd.ne']

end Ricci5.Kummer.Forms.IndependentMarking
