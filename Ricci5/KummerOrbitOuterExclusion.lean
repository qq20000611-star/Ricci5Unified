import Ricci5.KummerOrbitNegativeWindow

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

theorem outer_factor {R : ℝ} (hr : 0 < R) (y : Resolved)
    (hy : R ≤ radiusAt (R^8) y) :
    (physicalWeight (R^8) y)^2 * R^60 ≤ (radiusAt (R^8) y)^4 * (errorSize (R^8))^2 := by
  have id : R^60 = R^(3/2:ℝ) * (errorSize (R^8))^2 := by
    rw [errorSize,←Real.rpow_natCast_mul hr.le,←Real.rpow_mul_natCast hr.le,←Real.rpow_add hr]
    norm_num
  have rp := hr.trans_le hy
  have fac : (physicalWeight (R^8) y)^2 * (radiusAt (R^8) y)^(3/2:ℝ) =
      (radiusAt (R^8) y)^4 := by
    rw [physicalWeight,←Real.rpow_mul_natCast rp.le,←Real.rpow_add rp]
    norm_num
  rw [id,←mul_assoc,←fac]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hy (by norm_num)) (sq_nonneg _)) (sq_nonneg _)

theorem WindowBounds.outer {M : IndependentMarking} {b : SmoothPotentialTriple}
    {R C θ : ℝ} (bd : M.WindowBounds b (C*R^60)) (hr : 0 < R) (cp : 0 ≤ C)
    (tp : 0 < θ) (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2)
    {y : Resolved} (_yo : (ChartIndex.window w).chart.symm o = y)
    (hy : R ≤ radiusAt (R^8) y)
    (sub : let r := θ * radiusAt (R^8) y
           closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r) :
    let r := θ * radiusAt (R^8) y
    ∀ l : List C2, Short l → l.length ≤ 4 →
      (physicalWeight (R^8) y)^2 * ‖jetList l (chartTriple (.window w) o r r b) 0‖^2 ≤
        C / θ^4 * (errorSize (R^8))^2 := by
  intro r l hs hl
  let ρ := radiusAt (R^8) y
  have rp : 0 < ρ := hr.trans_le hy
  have rr : 0 < r := mul_pos tp rp
  refine (mul_le_mul_of_nonneg_left ((bd w o rr sub).2 l hs hl) (sq_nonneg _)).trans ?_
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (pow_pos rr _) (pow_pos tp _)]
  unfold r
  rw [mul_pow θ]
  linarith only [mul_le_mul_of_nonneg_right (outer_factor hr y hy)
    (mul_nonneg cp (pow_pos tp 4).le)]

theorem window_exclusion :
    ∃ F : ℝ, 0 < F ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose →
    ∀ {R θ C : ℝ}, 0 < R → 0 < θ → 0 ≤ C →
    ∀ {b : SmoothPotentialTriple}, M.WindowBounds b (C*R^60) →
    ∀ y, M.OuterWindow R θ y →
      M.peakValue (R^8) b y ≤ F*(C/θ^4)*(errorSize (R^8))^2 := by
  obtain ⟨F,fp,neg⟩ := window_negative
  refine ⟨F,fp,?_⟩
  intro M p s h det R θ C hr tp cp b bd y hy
  obtain ⟨hp,w,inst,o,yo,sub⟩ := hy
  let r := θ * radiusAt (R^8) y
  have rr : 0 < r := mul_pos tp (hr.trans_le hp)
  have cmp := neg M h det w o rr sub b
  rw [yo] at cmp
  have e := bd.outer hr cp tp w o yo hp sub [] (by simp [Short]) (by simp)
  rw [jetList] at e
  unfold peakValue
  refine (mul_le_mul_of_nonneg_left cmp (sq_nonneg _)).trans ?_
  rw [mul_left_comm,mul_assoc F (C / θ^4)]
  exact mul_le_mul_of_nonneg_left e fp.le

def RemainingPeaks (M : IndependentMarking) (T : SmoothPotentialTriple → SmoothPotentialTriple)
    (R K θ δ : ℝ) (S : Finset Resolved) : Prop :=
  ∀ n : ℕ, (∀ j ≤ n, M.WeightedEnergyBall (R^8) K (T^[j] originTriple)) →
    let b := T^[n+1] originTriple
    ∀ y, ¬M.OuterWindow R θ y →
    (∀ z, M.peakValue (R^8) b z ≤ M.peakValue (R^8) b y) →
    (K*errorSize (R^8))^2/2 < M.peakValue (R^8) b y →
    ∃ x ∈ S, y ∈ (boxFrame x).chart.source ∧
      physicalBox x y (R^8) δ ⊆ (boxFrame x).chart.target ∧
      let U := (boxFrame x).chart.symm '' physicalBox x y (R^8) δ
      flatMeasure.real U * (criticalWeight (R^8) y * M.negativeTotal b y) ≤
        2 * ∫ z in U, criticalWeight (R^8) z * M.negativeTotal b z ∂flatMeasure

theorem RemainingPeaks.full {M : IndependentMarking} {T : SmoothPotentialTriple → SmoothPotentialTriple}
    {R K θ δ : ℝ} {S : Finset Resolved} (rest : M.RemainingPeaks T R K θ δ S)
    (outside : ∀ n : ℕ, (∀ j ≤ n, M.WeightedEnergyBall (R^8) K (T^[j] originTriple)) →
      ∀ y, M.OuterWindow R θ y →
        M.peakValue (R^8) (T^[n+1] originTriple) y ≤ (K*errorSize (R^8))^2/2) :
    M.PeakOrbit T (R^8) K δ S := by
  intro n prev y mx high
  exact rest n prev y (fun hy => high.not_ge (outside n prev y hy)) mx high

end Ricci5.Kummer.Forms.IndependentMarking
