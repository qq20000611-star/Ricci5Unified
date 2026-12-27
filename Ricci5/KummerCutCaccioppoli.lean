import Ricci5.KummerFluxSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Caccioppoli estimate for the negative summand, with a free Young parameter. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {b : RealCovector} {f : Resolved → ℝ}

theorem cutEnergyFlux_square_weight (M : IndependentMarking)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (b : RealCovector) (y : Resolved) :
    M.cutEnergyFlux (fun z => f z * f z) b y = 2*f y * M.cutEnergyFlux f b y := by
  let F := M.atlas.frame y
  let x := F.parameter.val
  have df := (smooth_inCoordinates hf F).differentiableAt (by simp)
  have d : fderiv ℝ (inCoordinates F (fun z => f z * f z)) x =
      (2*f y) • fderiv ℝ (inCoordinates F f) x := by
    change fderiv ℝ (inCoordinates F f * inCoordinates F f) F.parameter.val = _
    rw [fderiv_mul df df]
    simp only [inCoordinates,Function.comp_apply,frame_inverse_parameter,two_mul,add_smul]
    rfl
  have sm (v u : C2 →L[ℝ] ℝ) (t : ℝ) : simpleTwo (t • v) u = t • simpleTwo v u := by
    ext w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw,ContinuousAlternatingMap.smul_apply,simpleTwo_eval,simpleTwo_eval]
    simp only [_root_.smul_apply,smul_eq_mul]
    ring
  have lin (A B : Two) (t : ℝ) : formPfCross (t • A) B = t * formPfCross A B := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply]
    ring
  unfold cutEnergyFlux
  dsimp only
  rw [d,sm,lin,mul_div_assoc]

theorem cutCost_continuous (M : IndependentMarking)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b) :
    Continuous (M.cutCost f b) := by
  have ct (i : Fin 3) : Continuous (fun z => M.cutRows f b z i) := by
    exact (M.wedgeMoment_continuous (cutCov_smooth hf hb) (e:=component i) rfl).sub
      (hf.continuous.mul (M.wedgeMoment_continuous hb (e:=component i) rfl))
  exact continuous_finsetSum Finset.univ fun i _ => (ct i).mul (ct i)

theorem cutEnergyFlux_young (h : M.Realizes p s) (det : M.densityClose)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b) (r : ℝ) (y : Resolved) :
    r * M.cutEnergyFlux (fun z => f z * f z) b y ≤
      f y * f y * M.exactEnergy b y + 4*r^2*M.cutCost f b y := by
  have c : 0 ≤ M.cutCost f b y := by
    unfold cutCost dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have e := M.exactEnergy_nonneg h b y
  rw [M.cutEnergyFlux_square_weight hf]
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (mul_self_nonneg _) e) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left (cutEnergyFlux_sq h det hf hb y)
    (sq_nonneg (2*r*f y)),sq_nonneg (f y * f y * M.exactEnergy b y - 4*r^2*M.cutCost f b y)]

theorem cut_caccioppoli (h : M.Realizes p s) (det : M.densityClose)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b) (r : ℝ) :
    (r-1) * (∫ y, f y * f y * M.negativeEnergy b y ∂flatMeasure) ≤
      (r+1) * (∫ y, f y * f y * M.positiveEnergy b y ∂flatMeasure) +
      4*r^2 * (∫ y, M.cutCost f b y ∂flatMeasure) := by
  have hf₂ : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => f y * f y) := hf.mul hf
  obtain ⟨iz,eq⟩ := M.localized_negative h hf₂ hb
  have ic := (M.cutCost_continuous hf hb).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf₂.continuous.continuousOn
  have mul {g : Resolved → ℝ} (ig : Integrable g flatMeasure) :
      Integrable (fun y => f y * f y * g y) flatMeasure :=
    ig.bdd_mul hf₂.continuous.aestronglyMeasurable (ae_of_all _ fun y => hC y (mem_univ y))
  obtain ⟨ip,im,_⟩ := M.paired_energy_identity h hb
  have pt (y) : r * M.cutEnergyFlux (fun z => f z * f z) b y ≤
      (f y * f y * M.positiveEnergy b y + f y * f y * M.negativeEnergy b y) +
        4*r^2*M.cutCost f b y := by
    simpa only [exactEnergy,mul_add] using cutEnergyFlux_young h det hf hb r y
  have le := integral_mono (iz.const_mul r)
    (((mul ip).add (mul im)).add (ic.const_mul (4*r^2))) pt
  have I := integral_add ((mul ip).add (mul im)) (ic.const_mul (4*r^2))
  simp only [Pi.add_apply,integral_const_mul] at I le
  rw [I,integral_add (mul ip) (mul im)] at le
  linarith only [le,congrArg (r * ·) eq]

end Ricci5.Kummer.Forms.IndependentMarking
