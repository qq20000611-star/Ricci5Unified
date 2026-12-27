import Ricci5.KummerA2Peano

/-! # Continuity and honest spatial Fréchet derivatives at the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {V : Tower} {T : ℝ} {z : Y} {w : Word}

theorem Peano.cont (p : Peano T V z) (j : degree w ≤ 2) (s : V w z = 0) :
    ContinuousWithinAt (V w) (slab T) z := by
  apply Metric.continuousWithinAt_iff.mpr
  intro ε e
  obtain ⟨δ,d,h⟩ := p (ε/2) (by positivity)
  let u := min 1 (δ/2)
  have a : 0 < u := lt_min (by norm_num) (by positivity)
  have b : u < δ := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨min u (u^2),by positivity,fun y t q => ?_⟩
  rw [Real.dist_eq,s,sub_zero]
  exact (h y t u a b (near_of_dist q) w j).trans_lt
    ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ a.le (min_le_left _ _))).trans_lt (by linarith))

theorem Peano.frechet (p : Peano T V z) (t : z ∈ slab T) (j : degree w = 2)
    (s : V w z = 0) :
    HasFDerivAt (fun x => V w (z.1,x)) (0 : E →L[ℝ] ℝ) z.2 := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε e
  obtain ⟨δ,d,h⟩ := p ε e
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,d,fun x k => ?_⟩
  simp only [Prod.mk.eta,s,zero_apply,sub_zero,Real.norm_eq_abs]
  by_cases u : x = z.2
  · simp [u,s]
  rw [dist_eq_norm] at k
  have q : Near z (z.1,x) ‖x-z.2‖ := ⟨le_rfl,by simp⟩
  have g := h (z.1,x) t _ (norm_sub_pos_iff.mpr u) k q w j.le
  simpa only [j,show (3:ℕ)-2=1 by rfl,pow_one] using g

theorem Peano.spatial (p : Peano T V z) (t : z ∈ slab T) (j : degree w = 2)
    (s : V w z = 0) (i : Ix) :
    HasDerivAt (fun u => V w (line z (dir (some i)) u)) 0 0 := by
  have u : HasDerivAt (fun y : ℝ => z.2 + y • e i) (e i) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add z.2
  have q := (p.frechet t j s).comp_hasDerivAt_of_eq 0 u (by simp)
  simpa only [Function.comp_def,space_line,zero_apply] using! q

end Ricci5.Kummer.AxisHeat
