import Ricci5.KummerAdjointOrientation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
open private coord_le from Ricci5.KummerNonlinearBackground

def adjointGap (Q : TripleMatrix) : Prop :=
  let a := 2 * Q 1 0 / Q 0 0
  let b := 2 * Q 2 0 / Q 0 0
  let c := 2 * Q 2 1 / Q 0 0
  let d := Q 1 1 / Q 0 0
  let e := Q 2 2 / Q 0 0
  0 < ratioDisc a b c d e ∧ ratioNorm a b c d e < ratioDisc a b c d e

theorem adjointGap_open : ∀ᶠ Q : TripleMatrix in 𝓝 1, adjointGap Q := by
  let D (Q : TripleMatrix) := ratioDisc (2*Q 1 0/Q 0 0) (2*Q 2 0/Q 0 0)
    (2*Q 2 1/Q 0 0) (Q 1 1/Q 0 0) (Q 2 2/Q 0 0)
  let N (Q : TripleMatrix) := ratioNorm (2*Q 1 0/Q 0 0) (2*Q 2 0/Q 0 0)
    (2*Q 2 1/Q 0 0) (Q 1 1/Q 0 0) (Q 2 2/Q 0 0)
  have d : ContinuousAt D 1 := by unfold D ratioDisc; fun_prop (disch := norm_num)
  have n : ContinuousAt N 1 := by unfold N ratioNorm; fun_prop (disch := norm_num)
  exact (continuousAt_const.eventually_lt d (by norm_num [D,ratioDisc,Matrix.one_apply])).and
    (n.eventually_lt d (by norm_num [N,D,ratioNorm,ratioDisc,Matrix.one_apply]))

theorem uniform_adjointGap (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Periods) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → ∀ y, adjointGap (M.wedgeDensity y) := by
  obtain ⟨H,hp,get⟩ := determinant_error C
  obtain ⟨δ,dp,sub⟩ := Metric.mem_nhds_iff.mp adjointGap_open
  have ct : Continuous (fun R : ℝ => 3 * (H * R^28)) :=
    continuous_const.mul (continuous_const.mul (continuous_id.pow 28))
  have small : ∀ᶠ R in 𝓝 (0:ℝ), 3 * (H * R^28) < δ :=
    ct.continuousAt.eventually_lt continuousAt_const (by simpa using dp)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min r 1,lt_min rp one_pos,?_⟩
  intro R hr p u s M h hm y
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  have hs : 3 * (H * R^28) < δ := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact rl))
  apply sub
  rw [mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ?_ hs
  have he := (get R ⟨hr.1,rt.le⟩ p u s M h hm y).2.1
  obtain ⟨k,e⟩ := M.density_model h y
  rw [e,raw_det _ (realizes_pos h k)] at he
  rw [e]
  apply Ricci5.PeriodMoments.norm_le_three_of_entries (by positivity)
  intro i j
  simp only [Matrix.sub_apply,raw,Matrix.one_apply,add_sub_cancel_left,abs_mul]
  exact (mul_le_mul (mul_le_mul he (coord_le (realizes_pos h k) i) (abs_nonneg _) (by positivity))
    (coord_le (realizes_pos h k) j) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem block_relations (M : IndependentMarking) (y : Resolved) :
    let F := M.atlas.frame y
    let T := M.rowRatio F.index F.parameter.val
    let Q := M.wedgeDensity y
    RatioRelations (T 1) (T 2) (2*Q 1 0/Q 0 0) (2*Q 2 0/Q 0 0)
      (2*Q 2 1/Q 0 0) (Q 1 1/Q 0 0) (Q 2 2/Q 0 0) := by
  intro F T Q
  let A := M.blockForm F.index F.parameter.val
  let m := Complex.normSq F.index.areaCoefficient
  have hn : 2*m ≠ 0 := area_nonzero F.index
  have hv (i j) : Q j i = formPfCross (A i) (A j) / (2*m) :=
    (M.marked_entry F (M.atlas.frame_active _) j i).symm
  have diag (k) : Q k k = formPf (A k) / m := by
    rw [hv,show formPfCross (A k) (A k) = 2 * formPf (A k) by
      simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]; ring]
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  have nz : m ≠ 0 := right_ne_zero_of_mul hn
  have hp : formPf (A 0) ≠ 0 := (M.block_pos _ _ 0).ne'
  have ratio (i j) : 2*Q j i/Q 0 0 = formPfCross (A i) (A j)/formPf (A 0) := by
    rw [hv i j,diag]
    field_simp
  rw [ratio,ratio,ratio,diag 1,diag 2,diag 0,div_div_div_cancel_right₀ nz,div_div_div_cancel_right₀ nz]
  exact ⟨symRatio_square _ _ hp,symRatio_square _ _ hp,ratio_mixed _ _ _ hp⟩
end Ricci5.Kummer.Forms.IndependentMarking
