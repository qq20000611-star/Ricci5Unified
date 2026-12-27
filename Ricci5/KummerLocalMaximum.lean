import Ricci5.KummerLapBarrier
import Ricci5.KummerScalarMax

/-! A strong local maximum principle in real coordinates. A small positive
multiple of an exponential centered at a lower point forces the new maximum
into the interior of a fixed closed ball and outside the lower region. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.LocalMetric.ShiftedSlice.Bochner

variable {d : ℕ} {g : CoordinateSpace d → CoordinateMatrix d}
  {F : CoordinateSpace d → ℝ} {p q z : CoordinateSpace d}

private theorem barrier_distance {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hp : radialSq q p < r^2) (h : lapBarrier q k p ≤ lapBarrier q k z) :
    dist z q ≤ r := by
  have a := Real.exp_le_exp.mp h
  have b : radialSq q z ≤ radialSq q p := by
    apply le_of_mul_le_mul_left _ hk
    linarith
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr.le).mpr
  intro i
  have le : (z i - q i)^2 ≤ radialSq q z :=
    Finset.single_le_sum (f:=fun j => (z j - q j)^2) (fun _ _ => _root_.sq_nonneg _)
      (Finset.mem_univ i)
  simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos hr] using
    sq_le_sq.mp (le.trans (b.trans hp.le))

/-- A subharmonic scalar attaining a local maximum is constant on
a neighbourhood. No assumptions away from the maximum are needed. -/
theorem strong_local_max (reg : ∀ᶠ x in 𝓝 p, RegularAt g x)
    (c2 : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 F x)
    (sub : ∀ᶠ x in 𝓝 p, 0 ≤ scalarLap g F x)
    (max : IsLocalMax F p) : ∀ᶠ x in 𝓝 p, F x = F p := by
  obtain ⟨r,hr,all⟩ := nhds_basis_closedBall.mem_iff.mp
    (reg.and (c2.and (sub.and (show ∀ᶠ x in 𝓝 p, F x ≤ F p from max))))
  have hr' := half_pos hr
  have sq : Continuous (fun y => radialSq y p) := by
    unfold radialSq
    fun_prop
  have ls : radialSq p p < (r/2)^2 := by simpa [radialSq] using sq_pos_of_pos hr'
  filter_upwards [ball_mem_nhds p hr', (sq.tendsto p).eventually_lt_const ls,
    show ∀ᶠ x in 𝓝 p, F x ≤ F p from max] with q near distQ le
  by_contra ne
  let ε := (F p - F q) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr (lt_of_le_of_ne le ne))
  have qin : q ∈ closedBall p r :=
    mem_closedBall.mpr ((mem_ball.mp near).trans (half_lt_self hr)).le
  obtain ⟨s,hs,low⟩ := Metric.eventually_nhds_iff.mp
    ((all qin).2.1.continuousAt.eventually (gt_mem_nhds (show F q < F p - ε by
      dsimp [ε] at he ⊢
      linarith)))
  let K := closedBall p r \ ball q s
  have hc : IsCompact K := (isCompact_closedBall p r).diff isOpen_ball
  obtain ⟨k,hk,hb⟩ := exists_lapBarrier (g:=g) (q:=q) hc
    (fun h => h.2 (mem_ball_self hs)) (fun _ h => (all h.1).1)
  let H := lapBarrier q k
  have hsmooth := lapBarrier_smooth q k
  have cont : ContinuousOn (fun y => F y + ε * H y) (closedBall p r) :=
    (show ContinuousOn F (closedBall p r) from fun _ hy =>
      (all hy).2.1.continuousAt.continuousWithinAt).add
      (continuousOn_const.mul hsmooth.continuous.continuousOn)
  obtain ⟨z,hz,mx⟩ := (isCompact_closedBall p r).exists_isMaxOn
    ⟨p,mem_closedBall_self hr.le⟩ cont
  obtain ⟨rg,df,sf,top⟩ := all hz
  have cmp : F p + ε * H p ≤ F z + ε * H z := mx (mem_closedBall_self hr.le)
  have hh : H p ≤ H z := le_of_mul_le_mul_left (by linarith) he
  have inside : z ∈ ball p r := mem_ball.mpr ((dist_triangle _ q _).trans_lt
    (by linarith [barrier_distance hk hr' distQ hh,mem_ball.mp near]))
  have out : z ∈ K := by
    refine ⟨hz,fun h => ?_⟩
    have l : F z < F p - ε := low (mem_ball.mp h)
    have upper : H z ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
        (Finset.sum_nonneg fun _ _ => _root_.sq_nonneg _))
    have pos : 0 < H p := Real.exp_pos _
    linarith [mul_pos he pos,mul_le_mul_of_nonneg_left upper he.le]
  have localMax := mx.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds inside) ball_subset_closedBall)
  have nonpos := scalarLap_nonpos rg (df.add (contDiffAt_const.mul hsmooth.contDiffAt)) localMax
  rw [scalarLap_add_mul g df hsmooth.contDiffAt ε] at nonpos
  exact (add_pos_of_nonneg_of_pos sf (mul_pos he (hb z out))).not_ge nonpos

end Ricci5.LocalMetric.ShiftedSlice.Bochner
