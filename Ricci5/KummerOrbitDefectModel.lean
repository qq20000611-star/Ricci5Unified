import Ricci5.KummerOrbitGridOrders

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
local instance instDefectModelTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open PoleFrame Radial

/-- Only the shell ratio depends on the moving period. The clipped inputs
are constants with respect to the relative parameters. -/
def defectModel (z : Period × (Fin 5 → ℝ)) :=
  let k := shellRatio z.1
  let V := z.2
  defectProfile ![V 0*k,k*V 1,V 2/k,V 3,V 4]

def defectData (c C R : ℝ) (x : C2) : Fin 5 → ℝ :=
  ![R^2,R^2 / max (radiusSq x) (R^2*shellCeiling c),
    min (3*shellCeiling C) (radiusSq x / R^2),
    min 3 (radiusSq x / modeShell),collarProfile modeShell x]

theorem defectModel_smooth {z : Period × (Fin 5 → ℝ)} (h : 0 < magnitude z.1) :
    ContDiffAt ℝ ∞ defectModel z := by
  have a : ContDiffAt ℝ ∞ capRatio z.1 :=
    ((mag_smooth h).div_const Real.pi).sqrt (div_pos h Real.pi_pos).ne'
  have b : ContDiffAt ℝ ∞ shellRatio z.1 :=
    (a.sqrt (ratio_pos h).1.ne').sqrt (Real.sqrt_pos.mpr (ratio_pos h).1).ne'
  have k := b.comp z (contDiffAt_fst (F:=Fin 5 → ℝ))
  have e (i : Fin 5) : ContDiffAt ℝ ∞ (fun q : Period × (Fin 5 → ℝ) => q.2 i) z :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp z contDiffAt_snd
  apply defectProfile_smooth.contDiffAt.comp (f:=fun q : Period × (Fin 5 → ℝ) =>
    ![q.2 0*shellRatio q.1,shellRatio q.1*q.2 1,q.2 2/shellRatio q.1,q.2 3,q.2 4]) z
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (e 0).mul k
  · exact k.mul (e 1)
  · exact (e 2).div k (ratio_pos h).2.ne'
  · exact e 3
  · exact e 4

theorem defectModel_eq {P : BackgroundScale} {w : Period} {c C R : ℝ}
    (hc : 0 < c) (rp : 0 < R) (hw : magnitude w ∈ Icc c C)
    (ha : P.S^4 = P.a) (hs : P.S < modeShell)
    (eq : P.S = R^2 * shellRatio w) (x : C2) :
    axisDefect P modeShell x = defectModel (w,defectData c C R x) := by
  let r := radiusSq x
  let k := shellRatio w
  have kp : 0 < k := (ratio_pos (hc.trans_le hw.1)).2
  have lo : R^2*shellCeiling c ≤ P.S := by
    rw [eq]
    exact mul_le_mul_of_nonneg_left (shellCeiling_mono hw.1) (sq_nonneg _)
  have hi : k ≤ shellCeiling C := shellCeiling_mono hw.2
  have e : min 3 (min (3*shellCeiling C) (r/R^2)/k) = min 3 (r/P.S) := by
    have a : r/R^2/k = r/P.S := by rw [eq]; change r/R^2/k = r/(R^2*k); field_simp
    by_cases l : r/R^2 ≤ 3*shellCeiling C
    · rw [min_eq_right l,a]
    · rw [min_eq_left (le_of_not_ge l),←a,min_eq_left ((le_div_iff₀ kp).mpr (by linarith)),
        min_eq_left ((le_div_iff₀ kp).mpr (by linarith))]
  have d := clipped_cutoff (min (3*shellCeiling C) (r/R^2)/k)
  rw [e] at d
  rw [defectProfile_eq ha hs]
  change defectScalar P.S (min 1 (P.S/r)) (cutoff (min 3 (r/P.S)))
    (deriv cutoff (min 3 (r/P.S))) (cutoff (min 3 (r/modeShell))) (collarProfile modeShell x) =
    defectScalar (R^2*k) (k*(R^2/max r (R^2*shellCeiling c)))
      (cutoff (min (3*shellCeiling C) (r/R^2)/k))
      (deriv cutoff (min (3*shellCeiling C) (r/R^2)/k))
      (cutoff (min 3 (r/modeShell))) (collarProfile modeShell x)
  rw [←d.1,←d.2,show R^2*k = P.S from eq.symm]
  by_cases h : r < P.S
  · have l := (div_lt_one P.hS).mpr h
    have m := (div_lt_one modeShell_pos).mpr (h.trans hs)
    rw [(clipped_cutoff _).1,(clipped_cutoff _).2,(clipped_cutoff _).1]
    unfold defectScalar collarProfile
    simp only [show radiusSq x = r from rfl,cutoff_inner l.le,cutoff_inner m.le,
      deriv_cutoff_inner l,deriv_cutoff_inner m,zero_div,mul_zero,zero_mul,sub_self,add_zero]
  · have le := le_of_not_gt h
    have hr := P.hS.trans_le le
    rw [max_eq_left (lo.trans le),min_eq_right ((div_le_one hr).mpr le),
      ←mul_div_assoc,mul_comm k,show R^2*k = P.S from eq.symm]


theorem defectData_bound {c C : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ R ∈ Ioo (0:ℝ) 1, ∀ x : C2,
      defectData c C R x ∈ closedBall 0 B := by
  let K := cutoffDerivativeBound / (2*modeShell^2)
  have kp : 0 ≤ K := div_nonneg cutoffDerivativeBound_spec.1 (by positivity)
  have mp := shellCeiling_pos hc
  have np : 0 ≤ shellCeiling C := Real.sqrt_nonneg _
  let B := 3 + 1/shellCeiling c + 3*shellCeiling C + K
  refine ⟨B,?_⟩
  intro R hr x
  have rp := hr.1
  have xp := radiusSq_nonneg x
  have sp := modeShell_pos
  have a : R^2 / max (radiusSq x) (R^2*shellCeiling c) ≤ 1/shellCeiling c := by
    have q := le_max_right (radiusSq x) (R^2*shellCeiling c)
    exact (div_le_div_iff₀ ((show 0 < R^2*shellCeiling c by positivity).trans_le q) mp).mpr
      (by rw [one_mul];exact q)
  have h := pow_le_one₀ hr.1.le hr.2.le (n:=2)
  unfold B
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have d : 0 < 1/shellCeiling c := by positivity
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (abs_of_nonneg (sq_nonneg R)).trans_le (by linarith)
  · exact (abs_of_nonneg (show 0 ≤ R^2 / max (radiusSq x) (R^2*shellCeiling c) by positivity)).trans_le
      (by linarith)
  · exact (abs_of_nonneg (show 0 ≤ min (3*shellCeiling C) (radiusSq x/R^2) by positivity)).trans_le
      ((min_le_left _ _).trans (by linarith))
  · exact (abs_of_nonneg (show 0 ≤ min 3 (radiusSq x/modeShell) by positivity)).trans_le
      ((min_le_left _ _).trans (by linarith))
  · exact (collarProfile_bound x).trans (show K ≤ _ by linarith)


theorem defectModel_bounds {c C : ℝ} (hc : 0 < c) :
    ∃ B : ℕ → ℝ, ∀ R ∈ Ioo (0:ℝ) 1, ∀ (x : C2) (p : Labels) (i : Tip) (u : Labels),
      magnitude ((p+u) i) ∈ Icc c C →
      let f := fun w : Labels => defectModel ((p+w) i,defectData c C R x)
      ContDiffAt ℝ ∞ f u ∧ ∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ B n := by
  obtain ⟨M,b⟩ := defectData_bound (C:=C) hc
  let T := Period × (Fin 5 → ℝ)
  let K := annulus c C ×ˢ closedBall (0:Fin 5 → ℝ) M
  have cp : IsCompact K := (compact_annulus c C).prod (isCompact_closedBall _ _)
  have sm (z) (hz : z ∈ K) := defectModel_smooth (hc.trans_le hz.1.1)
  choose B _ bd using fun n => compact_mixed_jets cp sm n 0
  refine ⟨B,?_⟩
  intro R hr x p i u hu f
  let A : Labels →L[ℝ] T := (ContinuousLinearMap.proj i).prod 0
  let o : T := (p i,defectData c C R x)
  have m : o + A u ∈ K := ⟨hu,by change (defectData c C R x + 0) ∈ _; rw [add_zero]; exact b R hr x⟩
  have a (v : Labels) (hv : ‖v‖ ≤ 1) : ‖A v‖ ≤ 1 := by
    change ‖(v i,(0:Fin 5 → ℝ))‖ ≤ 1
    rw [Prod.norm_def]
    exact max_le ((norm_le_pi_norm _ i).trans hv) (by simp)
  have e : f = fun v => defectModel (o+(0 : C2 →L[ℝ] T) 0+A v) := by
    funext v
    rw [map_zero,add_zero]
    change _ = defectModel (p i + v i,defectData c C R x + 0)
    rw [add_zero]; rfl
  rw [e]
  have q : o+(0 : C2 →L[ℝ] T) 0 + A u ∈ K := by simpa using m
  have d := (sm _ q).comp (f:=fun v => o+(0 : C2 →L[ℝ] T) 0+A v) u
    (contDiffAt_const.add A.contDiff.contDiffAt)
  refine ⟨d,fun n => grid_frechet_bound d ?_⟩
  intro l sh len
  exact (bd n o A 0 a (by simp) u 0 q l sh len).2 [] (by simp [Short]) le_rfl

end Ricci5.Kummer.Forms.IndependentMarking
