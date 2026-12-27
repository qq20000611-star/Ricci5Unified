import Ricci5.KummerTrackingOperations

/-! # Products and the identity map on a bounded parabolic neighborhood -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Tracking

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T S α r s : ℝ} {z y : Y} {f g : I → Field}
variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F F' : I → Y → V} {G : I → Y → W} {v v' : V} {w : W} {u : V → W}

omit [NormedSpace ℝ V] in
theorem pi {J : Type} [Fintype J] {H : I → Y → J → V} {b : J → V}
    (a : ∀ j, Track l T α (fun n y => H n y j) z (b j)) : Track l T α H z b := by
  refine ⟨tendsto_pi_nhds.mpr fun j => (a j).limit,?_⟩
  choose D m C c e using fun j => (a j).osc
  refine ⟨⋂ j, D j,Filter.iInter_mem.mpr m,∑ j, C j,Finset.sum_nonneg (fun j _ => c j),?_⟩
  filter_upwards [eventually_all.mpr e] with n d
  intro x h y j r v w
  rw [mem_iInter] at h j
  apply (dist_pi_le_iff (mul_nonneg (Finset.sum_nonneg fun j _ => c j)
    (Real.rpow_nonneg v.le _))).mpr
  intro i
  exact (d i _ (h i) _ (j i) _ v w).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => c i) (Finset.mem_univ i)) (by positivity))

theorem identity (l : Filter I) (T : ℝ) (z : Y) (k : Fraction α) :
    Track l T α (fun _ y => y) z z := by
  refine ⟨joint_snd.mono_right nhdsWithin_le_nhds,ball z 1,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos),2,by norm_num,?_⟩
  filter_upwards with n
  intro x e y g r p h
  rcases le_total r 1 with w|w
  · have u := Real.rpow_le_rpow_of_exponent_ge p w k.lt.le
    rw [Real.rpow_one] at u
    rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm]
    exact max_le (by nlinarith [h.time]) (by linarith [h.space])
  have i := Real.one_le_rpow w k.pos.le
  linarith [mem_ball.mp e,mem_ball.mp g,dist_triangle_right y x z]

theorem space (l : Filter I) (T : ℝ) (z : Y) (k : Fraction α) :
    Track l T α (fun _ y => y.2) z z.2 :=
  (identity l T z k).comp (u:=Prod.snd) contDiffAt_snd

end Ricci5.Tracking
