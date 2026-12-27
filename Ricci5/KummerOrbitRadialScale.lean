import Ricci5.KummerOrbitCompactZoom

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


def shellProfile (z : C2) := capD 1 1 z - 1

theorem shellProfile_smooth : ContDiff ℝ ∞ shellProfile :=
  (capD_smooth 1 one_pos).sub contDiff_const

def shellCenter (P : BackgroundScale) (o : C2) : C2 := (o.1,P.S⁻¹ • o.2)

theorem shell_zoom (P : BackgroundScale) (o x : C2) (r t : ℝ) :
    zoom (shellCenter P o) r (P.S⁻¹*t) x = shellCenter P (zoom o r t x) := by
  change (o.1 + r • x.1,P.S⁻¹ • o.2 + (P.S⁻¹*t) • x.2) =
    (o.1 + r • x.1,P.S⁻¹ • (o.2 + t • x.2))
  rw [smul_add,mul_smul]

theorem shell_radius (P : BackgroundScale) (z : C2) :
    radiusSq (shellCenter P z) = P.S⁻¹ * radiusSq z := by
  change ‖P.S⁻¹ • z.2‖ * CapMetric.weight z.1 = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P.hS),mul_assoc];rfl

theorem cap_radial_profile (P : BackgroundScale) (eq : P.S^4 = P.a)
    (o : C2) (r t : ℝ) :
    capRadial P o r t = (P.S^14 • ContinuousLinearMap.id ℝ ℝ) ∘
      (shellProfile ∘ zoom (shellCenter P o) r (P.S⁻¹*t)) := by
  funext x
  simp only [capRadial,Function.comp_apply,shell_zoom,shellProfile,capD,shell_radius,
    _root_.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  have e := congrFun (Radial.density_rescaled P.a P.hS.ne') (radiusSq (zoom o r t x))
  have k := congrFun (Radial.density_rescaled 1 (show (1:ℝ) ≠ 0 from one_ne_zero))
    (P.S⁻¹ * radiusSq (zoom o r t x))
  rw [e,k,←eq]
  have sp := P.hS
  field_simp

theorem shell_chart_location (P : BackgroundScale) (o : C2) {a ρ θ : ℝ}
    (hs : a^2 ≤ P.S) (hp : ‖o.1‖ ≤ 1) (ub : ρ^2 ≤ a^2 + radiusSq o)
    (ht : θ ∈ Ioc (0:ℝ) (1/64)) {x : C2} (hx : x ∈ closedBall (0:C2) 2)
    (onShell : radiusSq (zoom o θ (θ*ρ^2) x) ≤ 2*P.S) :
    ρ^2 ≤ 6*P.S ∧ |P.S⁻¹*(θ*ρ^2)| ≤ 1 ∧
    zoom (shellCenter P o) θ (P.S⁻¹*(θ*ρ^2)) x ∈ closedBall (0:C2) 2 := by
  let z := zoom o θ (θ*ρ^2) x
  have tp := ht.1
  have sp := P.hS
  have v : ‖z.2‖ ≤ 2*P.S := by
    have k : ‖z.2‖ ≤ radiusSq z := by
      unfold radiusSq CapMetric.weight
      nlinarith only [mul_nonneg (norm_nonneg z.2) (Complex.normSq_nonneg z.1)]
    exact k.trans onShell
  have h1 := (norm_fst_le x).trans (mem_closedBall_zero_iff.mp hx)
  have h2 := (norm_snd_le x).trans (mem_closedBall_zero_iff.mp hx)
  have le : ‖o.2‖ ≤ 2*P.S + ρ^2/32 := by
    have e : o.2 = z.2 - (θ*ρ^2) • x.2 := (add_sub_cancel_right _ _).symm
    refine (congrArg norm e).le.trans ((norm_sub_le _ _).trans (add_le_add v ?_))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul ht.2 h2 (norm_nonneg _) (by norm_num)) (sq_nonneg ρ)]
  have so : radiusSq o ≤ 2*‖o.2‖ := by
    unfold radiusSq CapMetric.weight
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg _) hp (n:=2)) (norm_nonneg o.2)]
  have bd : ρ^2 ≤ 6*P.S := by linarith only [so,le,sp,ub,hs]
  refine ⟨bd,?_,?_⟩
  · rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ sp]
    linarith only [bd,sp,mul_le_mul_of_nonneg_right ht.2 (sq_nonneg ρ)]
  rw [shell_zoom,mem_closedBall_zero_iff]
  change ‖(z.1,P.S⁻¹ • z.2)‖ ≤ 2
  rw [Prod.norm_def,max_le_iff]
  constructor
  · change ‖o.1 + θ • x.1‖ ≤ 2
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    linarith only [hp,mul_le_mul ht.2 h1 (norm_nonneg _) (by norm_num)]
  · change ‖P.S⁻¹ • z.2‖ ≤ 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sp),inv_mul_le_iff₀ sp,mul_comm]
    exact v

end Ricci5.Kummer.Forms.IndependentMarking
