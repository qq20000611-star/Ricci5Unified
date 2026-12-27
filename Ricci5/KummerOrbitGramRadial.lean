import Ricci5.KummerOrbitResponseShell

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


open PoleFrame Radial

def shellScalar (w : Period) (z : ℝ) :=
  capRatio w ^ 4 / shellRatio w ^ 2 * normalizedDefect (z / shellRatio w)

def shellMatrix (w : Period) (z : ℝ) : Mat :=
  fun i j => shellScalar w z * unitCoord w i * unitCoord w j

theorem shellMatrix_zero (w : Period) : shellMatrix w 0 = 0 := by
  ext i j
  simp [shellMatrix,shellScalar,normalizedDefect_off (u:=0) (Or.inl zero_lt_one)]

theorem shellMatrix_off {w : Period} {z : ℝ} (hw : 0 < magnitude w)
    (h : z < shellRatio w ∨ 2*shellRatio w < z) : shellMatrix w z = 0 := by
  have sp := (ratio_pos hw).2
  have q : z / shellRatio w < 1 ∨ 2 < z / shellRatio w := by
    rw [div_lt_iff₀ sp,lt_div_iff₀ sp,one_mul]
    exact h
  ext i j
  simp [shellMatrix,shellScalar,normalizedDefect_off q]

theorem shellMatrix_scale {R : ℝ} (rp : 0 < R) {w : Period} (hw : 0 < magnitude w)
    (z : ℝ) :
    raw (Radial.density (R^8 * capRatio w) (R^2 * shellRatio w) (R^2*z))
      ((R^8)^2 • w) = (1:Mat) + R^28 • shellMatrix w z := by
  have sp := (ratio_pos hw).2
  have d : Radial.density (R^8 * capRatio w) (R^2 * shellRatio w) (R^2*z) - 1 =
      R^28 * shellScalar w z := by
    have e := congrFun (density_rescaled (R^8 * capRatio w)
      (show R^2 * shellRatio w ≠ 0 by positivity)) (R^2*z)
    change Radial.density _ _ _ - 1 = _ at e
    rw [e,shellScalar,show (R^2 * shellRatio w)⁻¹ * (R^2*z) = z/shellRatio w by field_simp]
    field_simp
  have ha (i : Fin 3) : unitCoord ((R^8)^2 • w) i = unitCoord w i := by
    have h : 0 < (R^8)^2 := by positivity
    simp only [unitCoord,magnitude_scale _ h,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ h.ne']
  ext i j
  simp only [raw,d,ha,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,shellMatrix]
  ring

theorem shellMatrix_smooth {w : Period} (hw : 0 < magnitude w) (z : ℝ) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun q : Period × ℝ => shellMatrix q.1 q.2 i j) (w,z) := by
  have a : ContDiffAt ℝ ∞ capRatio w :=
    ((mag_smooth hw).div_const Real.pi).sqrt (div_pos hw Real.pi_pos).ne'
  have b : ContDiffAt ℝ ∞ shellRatio w :=
    (a.sqrt (ratio_pos hw).1.ne').sqrt (Real.sqrt_pos.mpr (ratio_pos hw).1).ne'
  have h (i) : ContDiffAt ℝ ∞ (fun v => unitCoord v i) w :=
    (contDiff_apply ℝ ℝ i).contDiffAt.div (mag_smooth hw) hw.ne'
  have l : ContDiffAt ℝ ∞ (fun q : Period × ℝ => capRatio q.1 ^ 4) (w,z) :=
    (a.comp (w,z) contDiffAt_fst).pow 4
  have r : ContDiffAt ℝ ∞ (fun q : Period × ℝ => shellRatio q.1 ^ 2) (w,z) :=
    (b.comp (w,z) contDiffAt_fst).pow 2
  have t : ContDiffAt ℝ ∞ (fun q : Period × ℝ => q.2 / shellRatio q.1) (w,z) :=
    contDiffAt_snd.div (b.comp (f:=Prod.fst) (w,z) contDiffAt_fst) (ratio_pos hw).2.ne'
  have s := (l.div r (pow_ne_zero 2 (ratio_pos hw).2.ne')).mul
    (normalizedDefect_smooth.contDiffAt.comp (w,z) t)
  exact
    (s.mul ((h i).comp (f:=Prod.fst) (w,z) contDiffAt_fst)).mul ((h j).comp (f:=Prod.fst) (w,z) contDiffAt_fst)


theorem shellCeiling_mono : Monotone shellCeiling := by
  intro x y e
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right e Real.pi_pos.le)))

theorem shellCeiling_pos {c : ℝ} (hc : 0 < c) : 0 < shellCeiling c :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hc Real.pi_pos)))

theorem wedge_shell_model {R c C : ℝ} (rp : 0 < R) (hc : 0 < c)
    (P : BackgroundScale) (y : Resolved) :
    ∃ (b : Tip) (z : ℝ), z ∈ Icc 0 (2*shellCeiling C) ∧
      (y ∉ responseShell (shellCeiling c ^ 2) ((2*shellCeiling C)^2) R → z = 0) ∧
      ∀ {M : IndependentMarking} {s : Tip → Bool} {p u : Labels}, M.atlas = P →
        M.Realizes (relativePeriod (R^8) p u) s →
        magnitude ((p+u) b) ∈ Icc c C →
        M.wedgeDensity y = (1:Mat) + R^28 • shellMatrix ((p+u) b) z := by
  let b := index (P.frame y).index
  have ub : 0 ≤ 2*shellCeiling C := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have rep {M : IndependentMarking} {s : Tip → Bool} {p u : Labels} (a : M.atlas = P)
      (h : M.Realizes (relativePeriod (R^8) p u) s) :
      M.wedgeDensity y = raw ((M.tip b).scale.relativeDensity y) (relativePeriod (R^8) p u b) := by
    have e := M.frame_raw h (M.atlas.frame y) (M.atlas.frame_active y)
    unfold wedgeDensity
    rw [a] at e ⊢
    exact e
  by_cases hy : y ∈ capZone
  · obtain ⟨t,l,x,eq,_⟩ := capZone_coords hy
    let z := radiusSq x.val / R^2
    have zp : 0 ≤ z := div_nonneg (radiusSq_nonneg _) (sq_nonneg _)
    have e : R^2*z = radiusSq x.val := mul_div_cancel₀ _ (by positivity)
    have f : fourth 0 y = z^2*R^4 := by
      rw [←eq,fourth_chart,←e];ring
    have q : y ∈ responseShell (shellCeiling c ^ 2) ((2*shellCeiling C)^2) R ↔
        z ∈ Icc (shellCeiling c) (2*shellCeiling C) := by
      simp only [responseShell,mem_inter_iff,hy,true_and,mem_preimage,mem_Icc,f,
        mul_le_mul_iff_left₀ (pow_pos rp 4),sq_le_sq₀ (shellCeiling_pos hc).le zp,sq_le_sq₀ zp ub]
    have model {M : IndependentMarking} {s : Tip → Bool} {p u : Labels} (a : M.atlas = P)
        (h : M.Realizes (relativePeriod (R^8) p u) s) (v : magnitude ((p+u) b) ∈ Icc c C) :
        M.wedgeDensity y = (1:Mat) + R^28 • shellMatrix ((p+u) b) z := by
      rw [rep a h,←eq,BackgroundScale.relativeDensity_cap,capD,(M.ratios rp h b).1,
        (M.ratios rp h b).2,←e]
      exact shellMatrix_scale rp (hc.trans_le v.1) z
    by_cases hz : z ∈ Icc (shellCeiling c) (2*shellCeiling C)
    · exact ⟨b,z,⟨zp,hz.2⟩,fun n => (n (q.mpr hz)).elim,fun a h v => model a h v⟩
    refine ⟨b,0,⟨le_rfl,ub⟩,fun _ => rfl,?_⟩
    intro M s p u a h v
    have off : z < shellRatio ((p+u) b) ∨ 2*shellRatio ((p+u) b) < z := by
      by_contra! bad
      exact hz ⟨(shellCeiling_mono v.1).trans bad.1,
        bad.2.trans (mul_le_mul_of_nonneg_left (shellCeiling_mono v.2) (by norm_num))⟩
    rw [model a h v,shellMatrix_off (hc.trans_le v.1) off,shellMatrix_zero]
  refine ⟨b,0,⟨le_rfl,ub⟩,fun _ => rfl,?_⟩
  intro M s p u a h _
  have far : y ∈ exterior (M.tip b).scale.S := by
    intro t ht
    exact far_active hy t ⟨ht.1,ht.2.trans (by unfold fixedS;linarith only [(M.tip b).scale.fit])⟩
  rw [rep a h,BackgroundScale.relativeDensity_exterior _ far,shellMatrix_zero]
  ext i j
  simp [raw,Matrix.one_apply]

end Ricci5.Kummer.Forms.IndependentMarking
