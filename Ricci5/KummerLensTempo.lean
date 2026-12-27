import Ricci5.KummerLensJacobian

/-! # Smoothness and time derivatives of normalized measurements -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

theorem inspect_smooth (h : Smooth S F ((zoom t r x).act z))
    (b : (zoom t r x).Inside T S z) (d : ℝ) : Smooth T (inspect d t r x F) z :=
  (Smooth.const d).mul (Map.smooth h b (by simp only [zoom]; unfold dilation; fun_prop))

theorem inspect_rate (h : Smooth S F ((zoom t r x).act z))
    (b : (zoom t r x).Inside T S z) (p : 0 < T) (m : z ∈ slab T) (d : ℝ) :
    rate T (inspect d t r x F) z = d*r^2 * rate S F ((zoom t r x).act z) := by
  have k := Map.deriv h b
  have q := (k.const_mul d).derivWithin (uniqueDiffOn_Icc p _ m)
  refine q.trans ?_
  change d * (rate S F ((zoom t r x).act z) * r^2) = _
  ring

theorem zoom_inside (h : 0 ≤ t) (q : t+r^2*T ≤ S) (z : Y) (x : E) :
    (zoom t r x).Inside T S z := by
  unfold Map.Inside
  filter_upwards [self_mem_nhdsWithin] with y m
  exact ⟨add_nonneg h (mul_nonneg (sq_nonneg r) m.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left m.2 (sq_nonneg _)) _).trans q⟩

end Ricci5.Lens
