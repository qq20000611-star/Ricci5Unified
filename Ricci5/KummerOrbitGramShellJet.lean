import Ricci5.KummerOrbitGramJet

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


open PoleFrame

def innerField (R : ℝ) (p : Labels) (b : Tip) (i : Fin 3) (o : C2) (θ t : ℝ)
    (w : Labels) (y : C2) :=
  gramInner (gramPath R p b (radiusSq (zoom o θ t y) / R^2) w) i

theorem innerField_off {R : ℝ} (rp : 0 < R) {p u : Labels} {b : Tip}
    (hp : 0 < magnitude ((p+u) b)) (i : Fin 3) (o : C2) (θ t : ℝ)
    {x : C2} (off : 2*(R^2*shellRatio ((p+u) b)) < radiusSq (zoom o θ t x))
    (v : Labels) :
    paramRate (innerField R p b i o θ t) u v =ᶠ[𝓝 x] fun _ => 0 := by
  have ct : Continuous (fun w : Labels => magnitude ((p+w) b)) :=
    mag_cont.comp ((continuous_apply b).comp (continuous_const.add continuous_id))
  have sh : Continuous (fun w : Labels => 2*shellRatio ((p+w) b)) :=
    continuous_const.mul (ct.div_const Real.pi).sqrt.sqrt.sqrt
  have lt : 2*shellRatio ((p+u) b) < radiusSq (zoom o θ t x) / R^2 := by
    rw [lt_div_iff₀ (by positivity : 0 < R^2)]
    linarith only [off]
  have z := (radiusSq_continuous.comp (zoom_smooth o θ t).continuous).div_const (R^2)
  filter_upwards [z.continuousAt.eventually (lt_mem_nhds lt)] with y hy
  have e : (fun w => innerField R p b i o θ t w y) =ᶠ[𝓝 u] fun _ => (0:Period) := by
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds hp),
      sh.continuousAt.eventually (gt_mem_nhds hy)] with w hw h
    simp [innerField,gramPath,gramInner,shellMatrix_off (w:=p b + w b)
      (z:=radiusSq (zoom o θ t y) / R^2) hw (Or.inr h)]
    rfl
  rw [paramRate,e.fderiv_eq]
  simp


theorem innerField_uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ J : ℝ, 0 ≤ J ∧
    ∀ {R : ℝ}, 0 < R → |-((R^8)^4)| ≤ r →
    ∀ (p u v : Labels) (b : Tip) (i : Fin 3),
    ‖p+u‖ ≤ C → magnitude ((p+u) b) ∈ Icc c C → ‖v‖ ≤ 1 →
    ∀ (P : BackgroundScale), P.S = R^2 * shellRatio ((p+u) b) →
    ∀ (o : C2) {θ t : ℝ}, |θ| ≤ 1 → |P.S⁻¹*t| ≤ 1 →
    ∀ x, zoom (shellCenter P o) θ (P.S⁻¹*t) x ∈ closedBall (0:C2) 2 →
    let F := paramRate (innerField R p b i o θ t) u v
    ContDiffAt ℝ ∞ F x ∧ ∀ l, Short l → l.length ≤ n →
      R^28 * ‖jetList l F x‖ ≤ 2*(P.S^14*J) := by
  obtain ⟨r,rp,bd⟩ := shellGramRow_uniform hc C
  refine ⟨r,rp,?_⟩
  intro n
  obtain ⟨G,gp,est⟩ := bd n
  have sp := shellCeiling_pos hc
  refine ⟨G / shellCeiling c ^ 14,by positivity,?_⟩
  intro R hr rt p u v b i hq h hv P eq o θ t ht hs x hx F
  let e := (-((R^8)^4),shellRatio ((p+u) b))
  let A := (0 : C2 →L[ℝ] ℝ × ℝ).prod (stretchMap θ (P.S⁻¹*t))
  have small (w : C2) (hw : ‖w‖ ≤ 1) : ‖A w‖ ≤ 1 := by
    change ‖((0:ℝ × ℝ),stretchMap θ (P.S⁻¹*t) w)‖ ≤ 1
    simpa [Prod.norm_def] using stretch_bound ht hs hw
  have add (y) : (e,shellCenter P o) + A y =
      (e,zoom (shellCenter P o) θ (P.S⁻¹*t) y) := by simp [A,zoom]
  have pos := (ratio_pos (hc.trans_le h.1)).2
  have mem : (p+u,(e,shellCenter P o)+A x) ∈ shellGramSet b c C r := by
    rw [add]
    exact ⟨⟨mem_closedBall_zero_iff.mpr hq,h⟩,⟨abs_le.mp rt,pos.le,shellCeiling_mono h.2⟩,hx⟩
  have ident (y : C2) (w : Labels) :
      innerField R p b i o θ t w y = shellGramRow b i (p+w,(e,shellCenter P o)+A y) := by
    have z : radiusSq (zoom o θ t y) / R^2 =
        shellRatio ((p+u) b) * (P.S⁻¹ * radiusSq (zoom o θ t y)) := by
      rw [eq];field_simp
    rw [add,shellGramRow,shell_zoom,shell_radius,innerField,z]
    rfl
  obtain ⟨sm,gb⟩ := est b i p u v _ A hv small x mem (innerField R p b i o θ t)
    (Eventually.of_forall fun y => Eventually.of_forall (ident y))
  refine ⟨sm,?_⟩
  intro l ls len
  apply (mul_le_mul_of_nonneg_left (gb l ls len) (pow_nonneg hr.le 28)).trans
  have low : shellCeiling c ≤ shellRatio ((p+u) b) := shellCeiling_mono h.1
  rw [eq,mul_pow,←pow_mul,←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le low 14)
    (show 0 ≤ R^28*G by positivity)
  change R^28 * G * shellCeiling c ^ 14 ≤ 2 * (R^28 * shellRatio ((p+u) b)^14 * G)
  nlinarith only [k,show 0 ≤ R^28*G*shellRatio ((p+u) b)^14 by positivity]

end Ricci5.Kummer.Forms.IndependentMarking
