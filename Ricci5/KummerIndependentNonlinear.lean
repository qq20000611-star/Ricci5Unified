import Ricci5.KummerIndependentDefect

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The local nonlinear wedge equation simultaneously over the actual
independent-period triple. No identification with a closed correction is assumed. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
open FibreWeight
open Gram.Nonlinear

open private deviation_le modulus from Ricci5.KummerNonlinearBackground

private theorem deviation_linear :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ d : ℝ, |d-1| < r →
      ∀ v : Period, 0 < magnitude v → ‖deviation d v‖ ≤ K*|d-1| := by
  let f := fun d : ℝ => d^(-(1/3):ℝ)
  have sm : ContDiffAt ℝ 1 f 1 := contDiffAt_id.rpow_const_of_ne one_ne_zero
  obtain ⟨k,U,hu,lip⟩ := sm.exists_lipschitzOnWith
  have bd : ∀ᶠ d in 𝓝 (1:ℝ), |f d| < 2 :=
    sm.continuousAt.abs.eventually_lt continuousAt_const (by norm_num [f])
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu bd)
  refine ⟨r,3*((k:ℝ)+2),rp,by positivity,?_⟩
  intro d hd v hv
  have mem := inc (show d ∈ ball (1:ℝ) r from hd)
  have e := lip.dist_le_mul d mem.1 1 (mem_of_mem_nhds hu)
  rw [Real.dist_eq,Real.dist_eq,show f 1=1 by simp [f]] at e
  refine (deviation_le d hv).trans ?_
  change 3*(|f d-1|+|f d| * |d-1|) ≤ _
  linarith only [e,mul_le_mul_of_nonneg_right (le_of_lt (show |f d|<2 from mem.2)) (abs_nonneg (d-1))]

def defectAt (M : IndependentMarking) (y : Resolved) := normalized (M.wedgeDensity y) - 1

def response (M : IndependentMarking) (y : Resolved) (B : Mat) :=
  selfDualCorrection (M.defectAt y) B

theorem uniform_defect (C : ℝ) :
    ∃ r H : ℝ, 0 < r ∧ 0 < H ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Periods) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → ∀ y : Resolved,
      (M.defectAt y).IsSymm ∧ ‖M.defectAt y‖ ≤ H*R^28 ∧
      radiusAt (R^8) y ^ (5/4:ℝ) * ‖M.defectAt y‖ ≤ H*(R^8)^(117/32:ℝ) := by
  obtain ⟨H,hp,get⟩ := determinant_error C
  obtain ⟨d,K,dp,kp,lin⟩ := deviation_linear
  have small : ∀ᶠ R in 𝓝 (0:ℝ), H*R^28 < d :=
    (show Continuous (fun R : ℝ => H*R^28) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using dp)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min 1 r,K*H,lt_min one_pos rp,mul_pos kp hp,?_⟩
  intro R hr p u s M h hm y
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  have e : H*R^28 < d := inc (mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs,abs_of_pos hr.1]))
  obtain ⟨_,bd,w⟩ := get R ⟨hr.1,rl.le⟩ p u s M h hm y
  obtain ⟨b,hb⟩ := M.density_model h y
  have mag := realizes_pos h b
  rw [hb,raw_det _ mag] at bd w
  have le := lin _ (bd.trans_lt e) _ mag
  rw [defectAt,hb]
  refine ⟨deviation_symm _ _,le.trans ((mul_le_mul_of_nonneg_left bd kp.le).trans_eq
    (mul_assoc _ _ _).symm),?_⟩
  have pos := hr.1
  have t := (pow_pos pos 8).trans_le (radius_lower (pow_pos pos 8) y)
  refine (mul_le_mul_of_nonneg_left le (Real.rpow_nonneg t.le _)).trans ?_
  rw [mul_left_comm, mul_assoc K H]
  exact mul_le_mul_of_nonneg_left w kp.le

def finalGram (z : Pair) :=
  let A := selfDualCorrection z.1 z.2
  (1+A)*(1+z.1)*(1+A).transpose-z.2*z.2.transpose

private theorem local_response :
    ∃ b L : ℝ, 0 < b ∧ 0 < L ∧ ∀ D : Mat, ‖D‖ < b → D.IsSymm →
      ‖selfDualCorrection D 0‖ ≤ L*‖D‖ ∧
      ∀ B : Mat, ‖B‖ < b →
        let A := selfDualCorrection D B
        A.IsSymm ∧ A.trace = 0 ∧ tracefree (finalGram (D,B)) = 0 ∧
        0 < (finalGram (D,B)).det ∧
        ∀ V : Mat, ‖V‖ < b →
          ‖A - selfDualCorrection D V‖ ≤ L*(‖B‖+‖V‖)*‖B-V‖ := by
  obtain ⟨r,K,rp,_,quad⟩ := quadratic_difference
  obtain ⟨k,U,hu,lip⟩ := (selfDual_smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ (⊤:ℕ∞))).exists_lipschitzOnWith
  have ct : ContinuousAt finalGram 0 := by
    have sc := selfDual_smooth.continuousAt
    change ContinuousAt (fun z : Pair => (1+selfDualCorrection z.1 z.2)*(1+z.1)*
      transposeMap (1+selfDualCorrection z.1 z.2)-z.2*transposeMap z.2) 0
    exact (((continuousAt_const.add sc).mul (continuousAt_const.add continuousAt_fst)).mul
      (transposeMap.continuous.continuousAt.comp (continuousAt_const.add sc))).sub
      (continuousAt_snd.mul (transposeMap.continuous.continuousAt.comp continuousAt_snd))
  have pos : ∀ᶠ z in 𝓝 (0:Pair), 0 < (finalGram z).det :=
    continuousAt_const.eventually_lt
      ((show Continuous (fun m : Mat => m.det) from continuous_id.matrix_det).continuousAt.comp ct)
      (by simp [finalGram])
  obtain ⟨d,dp,inc⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hu (full_wedge.and pos))
  let L := max (1+(k:ℝ)) K
  have lk : (k:ℝ) ≤ L := (le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _)
  refine ⟨min r d,L,lt_min rp dp,(by positivity : (0:ℝ)<1+k).trans_le (le_max_left _ _),?_⟩
  intro D hd sym
  have fit (B : Mat) (hB : ‖B‖ < min r d) : ‖(D,B)‖ < min r d := max_lt hd hB
  have dz := fit 0 (by rw [norm_zero]; exact lt_min rp dp)
  have iz := inc (mem_ball_zero_iff.mpr (lt_min_iff.mp dz).2)
  constructor
  · have e := lip.dist_le_mul (D,0) iz.1 0 (mem_of_mem_nhds hu)
    simp [Prod.norm_def] at e
    exact e.trans (mul_le_mul_of_nonneg_right lk (norm_nonneg _))
  intro B hB
  have mem := inc (mem_ball_zero_iff.mpr (lt_min_iff.mp (fit B hB)).2)
  obtain ⟨sa,tr,eqn⟩ := mem.2.1 sym
  refine ⟨sa,tr,eqn,mem.2.2,fun V hV => ?_⟩
  exact (quad D B V (lt_min_iff.mp (fit B hB)).1 (lt_min_iff.mp (fit V hV)).1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (norm_nonneg _))

theorem scalar_of_tracefree {Q : Mat} (eqn : tracefree Q = 0) (pos : 0 < Q.det) :
    ∃ t : ℝ, 0 < t ∧ Q = t • (1 : Mat) := by
  let t := Q.trace/3
  have eq : Q = t • (1 : Mat) := by
    have e : tracePart Q = 0 := (tracePart_eq Q).trans eqn
    rw [tracePart_apply] at e
    exact sub_eq_zero.mp e
  refine ⟨t,?_,eq⟩
  rw [eq,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one] at pos
  by_contra! ht
  exact pos.not_ge (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht)

/-- The constants are common to every point and every independent period
direction. The letter B denotes the anti-self-dual coefficient matrix. -/
theorem independent_response (C : ℝ) :
    ∃ r b K L : ℝ, 0 < r ∧ 0 < b ∧ 0 < K ∧ 0 < L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Periods) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → ∀ y : Resolved,
      radiusAt (R^8) y ^ (5/4:ℝ) * ‖M.response y 0‖ ≤ K*(R^8)^(117/32:ℝ) ∧
      ∀ B : Mat, ‖B‖ < b →
        let A := M.response y B
        A.IsSymm ∧ A.trace = 0 ∧
        (∃ t : ℝ, 0 < t ∧ (1+A)*normalized (M.wedgeDensity y)*(1+A).transpose -
          B*B.transpose = t • (1 : Mat)) ∧
        ∀ V : Mat, ‖V‖ < b →
          ‖A - M.response y V‖ ≤ L*(‖B‖+‖V‖)*‖B-V‖ := by
  obtain ⟨r,H,rp,hp,get⟩ := uniform_defect C
  obtain ⟨b,L,bp,lp,sol⟩ := local_response
  have small : ∀ᶠ R in 𝓝 (0:ℝ), H*R^28 < b :=
    (show Continuous (fun R : ℝ => H*R^28) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using bp)
  obtain ⟨d,dp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min r d,b,L*H,L,lt_min rp dp,bp,mul_pos lp hp,lp,?_⟩
  intro R hr p u s M h hm y
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  have e : H*R^28 < b := inc (mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs,abs_of_pos hr.1]))
  obtain ⟨sym,bd,w⟩ := get R ⟨hr.1,rl⟩ p u s M h hm y
  obtain ⟨z,all⟩ := sol _ (bd.trans_lt e) sym
  constructor
  · have pos := hr.1
    have t := (pow_pos pos 8).trans_le (radius_lower (pow_pos pos 8) y)
    refine (mul_le_mul_of_nonneg_left z (Real.rpow_nonneg t.le _)).trans ?_
    rw [mul_left_comm,mul_assoc L H]
    exact mul_le_mul_of_nonneg_left w lp.le
  intro B hB
  obtain ⟨hs,ht,eqn,det,diff⟩ := all B hB
  refine ⟨hs,ht,?_,diff⟩
  obtain ⟨t,tp,te⟩ := scalar_of_tracefree eqn det
  refine ⟨t,tp,?_⟩
  have iden : 1 + M.defectAt y = normalized (M.wedgeDensity y) := by unfold defectAt; abel
  unfold finalGram at te
  dsimp only at te
  rw [iden] at te
  exact te

end Ricci5.Kummer.Forms.IndependentMarking
