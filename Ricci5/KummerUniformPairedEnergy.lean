import Ricci5.KummerPairedEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Near-isometry for the negative component on the actual range.
Uniform in all sixteen independent rotations and scales. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open scoped Matrix

theorem unit_projection_sq {p : Period} (hp : 0 < magnitude p) (v : Period) :
    (unitCoord p ⬝ᵥ v)^2 ≤ v ⬝ᵥ v := by
  have eq : unitCoord p ⬝ᵥ unitCoord p = 1 := by
    simpa only [dotProduct,Fin.sum_univ_three,sq] using unit_sq hp
  have hn (w : Period) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have h := hn (v - (unitCoord p ⬝ᵥ v) • unitCoord p)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,eq,dotProduct_comm v (unitCoord p)] at h
  simp only [smul_eq_mul] at h
  linarith

theorem raw_quadratic (p v : Period) (d : ℝ) :
    (raw d p *ᵥ v) ⬝ᵥ v = v ⬝ᵥ v + (d-1) * (unitCoord p ⬝ᵥ v)^2 := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,raw]
  ring

def rowEnergy (M : IndependentMarking) (a : RealCovector) (y : Resolved) :=
  M.pairedDerivative a y ⬝ᵥ M.pairedDerivative a y

theorem energy_window (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (a : RealCovector) (y : Resolved) {ε : ℝ}
    (he : |(M.wedgeDensity y).det-1| ≤ ε) (hs : ε ≤ 1/2) :
    M.rowEnergy a y ≤ M.positiveEnergy a y ∧
      M.positiveEnergy a y ≤ (1+2*ε) * M.rowEnergy a y := by
  obtain ⟨b,e⟩ := M.density_model h y
  let d := (M.tip b).scale.relativeDensity y
  have hp := realizes_pos h b
  have dp : 0 < d := (M.tip b).scale.relativeDensity_positive y
  have dl : d ≤ 1 := RealGeometry.relativeDensity_le_one _ _
  rw [e,raw_det _ hp] at he
  have ed : 1 - d ≤ ε := by linarith [(abs_le.mp he).1]
  have inv : (M.wedgeDensity y)⁻¹ = raw d⁻¹ (p b) := by
    apply Matrix.inv_eq_right_inv
    rw [e,raw_mul _ _ hp,mul_inv_cancel₀ dp.ne',raw_one]
  have lo : 0 ≤ d⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ dp).mpr dl)
  have hi : d⁻¹ - 1 ≤ 2*ε := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ dp]
    nlinarith [mul_nonneg (by linarith : 0 ≤ ε) (show 0 ≤ d-1/2 by linarith)]
  let v := M.pairedDerivative a y
  have nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  rw [positiveEnergy,planeCoeff,inv,raw_quadratic]
  refine ⟨le_add_of_nonneg_right (mul_nonneg lo (sq_nonneg _)),?_⟩
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_mul hi (unit_projection_sq hp v) (sq_nonneg _) (by linarith))

theorem uniform_paired_energy (C : ℝ) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Tip → Period) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → ∀ a : RealCovector, SmoothCovector a →
      (∫ y, M.rowEnergy a y ∂flatMeasure) ≤ (∫ y, M.negativeEnergy a y ∂flatMeasure) ∧
      (∫ y, M.negativeEnergy a y ∂flatMeasure) ≤
        (1 + K * R^28) * ∫ y, M.rowEnergy a y ∂flatMeasure := by
  obtain ⟨H,hp,get⟩ := determinant_error C
  have ct : Continuous (fun R : ℝ => H * R^28) := continuous_const.mul (continuous_id.pow 28)
  have small : ∀ᶠ R in 𝓝 (0:ℝ), H * R^28 < 1/2 :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min r 1,2*H,lt_min rp one_pos,by positivity,?_⟩
  intro R hr p u s M h hm a ha
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  have hs : H * R^28 < 1/2 := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact rl))
  have bounds (y : Resolved) := M.energy_window h a y
    (get R ⟨hr.1,rt.le⟩ p u s M h hm y).2.1 hs.le
  have ca (i) : Continuous (fun y => M.pairedDerivative a y i) :=
    M.wedgeMoment_continuous ha (e:=component i) rfl
  have cr : Continuous (M.rowEnergy a) :=
    continuous_finsetSum Finset.univ fun i _ => (ca i).mul (ca i)
  have ir : Integrable (M.rowEnergy a) flatMeasure :=
    cr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨ip,_,eq⟩ := M.paired_energy_identity h ha
  rw [eq,mul_assoc (2:ℝ) H,←integral_const_mul]
  exact ⟨integral_mono ir ip (fun y => (bounds y).1),
    integral_mono ip (ir.const_mul _) (fun y => (bounds y).2)⟩

end Ricci5.Kummer.Forms.IndependentMarking
