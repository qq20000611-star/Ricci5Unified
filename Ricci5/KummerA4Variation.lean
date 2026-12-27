import Ricci5.KummerA4Weights

/-! # Center-relative variation, square-root comparability, and the normalized full norm -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {W : Phase} {u v : Point} {M r L : ℝ}

theorem Compressed.difference (g : Compressed p r L M (mag W u))
    (d : 0 < r) (a : 0 < L) (n : 0 ≤ M) (i : u ∈ p.strip)
    (k : ∀ j, Classical p (W j)) (h : ∀ j, Full (cyl p u (2*L)) (W j) p.α p.n r M)
    (w : v ∈ cyl p u (2*L)) (j : Fin 2) :
    |W j .v v - W j .v u| ≤ mag W u/4 := by
  have f := g 1 le_rfl
  have t := g 2 (by norm_num)
  rw [Real.rpow_one] at f
  rw [Real.rpow_two] at t
  have l := cyl_close w
  apply ((rect_cyl p _ _).variation (k j) (cyl_self i (by positivity)) w
    ((h j).sup .z) ((h j).sup .t)).trans
  simp only [deg]
  exact (add_le_add ((mul_le_mul_of_nonneg_left l.space (by positivity)).trans f)
    ((mul_le_mul_of_nonneg_left l.time (by positivity)).trans t)).trans (by linarith)

theorem mag_compare (h : ∀ i, |W i .v v-W i .v u| ≤ mag W u/4) :
    mag W u/4 ≤ mag W v ∧ mag W v ≤ 3*mag W u := by
  have l (i) : |W i .v u| ≤ mag W v + mag W u/4 := by
    linarith only [abs_sub_abs_le_abs_sub (W i .v u) (W i .v v),
      abs_sub_comm (W i .v v) (W i .v u),le_mag W v i,h i]
  have k (i) : |W i .v v| ≤ mag W u + mag W u/4 := by
    linarith only [abs_sub_abs_le_abs_sub (W i .v v) (W i .v u),le_mag W u i,h i]
  exact ⟨by linarith only [mag_upper W u l],by linarith only [mag_upper W v k,mag_nn W u]⟩

theorem half_compare (h : mag W u/4 ≤ mag W v ∧ mag W v ≤ 3*mag W u) :
    halfScale W u/2 ≤ halfScale W v ∧ halfScale W v ≤ 2*halfScale W u := by
  have l := mag_nn W u
  unfold halfScale
  constructor <;> rw [←sq_le_sq₀ (by positivity) (by positivity)] <;>
    nlinarith [Real.sq_sqrt l,Real.sq_sqrt (mag_nn W v),h.1,h.2]

structure Slow (p : Params) (W : Phase) (u : Point) (L : ℝ) : Prop where
  mag : ∀ v ∈ cyl p u (2*L), Terminal.mag W u/4 ≤ Terminal.mag W v ∧
    Terminal.mag W v ≤ 3*Terminal.mag W u
  half : ∀ v ∈ cyl p u (2*L), halfScale W u/2 ≤ halfScale W v ∧
    halfScale W v ≤ 2*halfScale W u
  norm : Readings p W (cyl p u (2*L)) 0 L (3*Terminal.mag W u)

theorem Compressed.slow (g : Compressed p r L M (mag W u))
    (d : 0 < r) (a : 0 < L) (n : 0 ≤ M) (i : u ∈ p.strip)
    (k : ∀ j, Classical p (W j)) (h : ∀ j, Full (cyl p u (2*L)) (W j) p.α p.n r M) :
    Slow p W u L := by
  have b (v) (w : v ∈ cyl p u (2*L)) := mag_compare (g.difference d a n i k h w)
  refine ⟨b,fun v w => half_compare (b v w),readings (rect_cyl _ _ _) a
    (mul_nonneg (by norm_num) (mag_nn _ _)) k (fun j => ?_)⟩
  exact g.full a d n (mag_nn _ _) (h j) (fun v w => (le_mag _ _ j).trans (b v w).2)

end Ricci5.Kummer.Terminal
