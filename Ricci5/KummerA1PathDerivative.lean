import Ricci5.KummerA1PathSpace

/-! # Uniform differentiation on a compact set with values in a Banach space -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Set Y} {K : Set P} {f : Y → P → V} {z : Y} 
  [CompactSpace K] [OpenD D]


theorem Joint.path_has (j : Joint D K f) (p : z ∈ D) :
    HasFDerivAt (asPath K f) (boundApply (asPath K (leftDiff f) z)) z := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c h
  have m := (domain_open _).mem_nhds p
  have n := j.dLeft.path_cont.continuousAt m
  obtain ⟨r,d,e⟩ := Metric.mem_nhds_iff.mp (inter_mem m
    (n (Metric.ball_mem_nhds _ h)))
  have v : Metric.ball z r ⊆ D := fun _ g => (e g).1
  have u := Metric.mem_ball_self d (x:=z)
  filter_upwards [Metric.ball_mem_nhds z d] with y b
  refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun w => ?_)
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,j.path_spec (v b),j.path_spec p,
    boundApply_eval,j.dLeft.path_spec p]
  apply (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f:=fun x => f x w) (f':=fun x => leftDiff f x w)
    (fun _ g => (j.hasLeft (v g) w.prop).hasFDerivWithinAt) _ u b
  intro x g
  have l := (e g).2
  rw [mem_preimage,Metric.mem_ball,dist_eq_norm] at l
  have a := (ContinuousMap.norm_coe_le_norm _ w).trans l.le
  rw [ContinuousMap.sub_apply,j.dLeft.path_spec (v g),j.dLeft.path_spec p] at a
  exact a

theorem Joint.path_finite (j : Joint D K f) (n : ℕ) :
    ContDiffOn ℝ n (asPath K f) D := by
  induction n generalizing V with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact j.path_cont
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (domain_open _)]
    refine ⟨fun _ e => (j.path_has e).differentiableAt.differentiableWithinAt,by simp,?_⟩
    let B : C(K,Y →L[ℝ] V) →L[ℝ] Y →L[ℝ] C(K,V) := boundApply
    have b : ContDiff ℝ n B := @ContinuousLinearMap.contDiff ℝ (C(K,Y →L[ℝ] V))
      (Y →L[ℝ] C(K,V)) _ _ _ _ _ n B
    have g : ContDiffOn ℝ n (fun z => boundApply (asPath K (leftDiff f) z)) D :=
      b.comp_contDiffOn (ih j.dLeft)
    exact g.congr (fun _ e => (j.path_has e).fderiv)

theorem Joint.path_smooth (j : Joint D K f) (p : z ∈ D) :
    ContDiffAt ℝ ∞ (asPath K f) z :=
  (contDiffOn_infty.mpr j.path_finite).contDiffAt ((domain_open _).mem_nhds p)

end Ricci5.Kummer.AxisChart
