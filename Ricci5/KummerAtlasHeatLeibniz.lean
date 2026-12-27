import Ricci5.KummerAtlasHeatSlice

/-! # Product and sum formulas in a chart, including the initial and terminal faces -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {f g : E → ℝ}

theorem dx_two_add (q : ContDiffAt ℝ 2 f x) (r : ContDiffAt ℝ 2 g x) (i j : Ix) :
    dx i (dx j (f+g)) x = dx i (dx j f) x + dx i (dx j g) x := by
  rw [←dx_add (dx_diff q j) (dx_diff r j)]
  apply dx_congr
  filter_upwards [q.eventually (by simp),r.eventually (by simp)] with y a b
  exact dx_add (a.differentiableAt (by simp)) (b.differentiableAt (by simp)) j

theorem dx_two_mul (q : ContDiffAt ℝ 2 f x) (r : ContDiffAt ℝ 2 g x) (i j : Ix) :
    dx i (dx j (f*g)) x = dx i (dx j f) x * g x + dx j f x * dx i g x +
      (dx i f x * dx j g x + f x * dx i (dx j g) x) := by
  have a := q.differentiableAt (by simp)
  have b := r.differentiableAt (by simp)
  rw [←dx_mul (dx_diff q j) b,←dx_mul a (dx_diff r j),
    ←dx_add ((dx_diff q j).mul b) (a.mul (dx_diff r j))]
  apply dx_congr
  filter_upwards [q.eventually (by simp),r.eventually (by simp)] with y u v
  exact dx_mul (u.differentiableAt (by simp)) (v.differentiableAt (by simp)) j

namespace Smooth
variable (a : Smooth T F z) (b : Smooth T G z)
include a b

theorem add : Smooth T (F+G) z := ⟨a.space.add b.space,a.time.add b.time⟩
theorem mul : Smooth T (F*G) z := ⟨a.space.mul b.space,a.time.mul b.time⟩

theorem ds_add (i : Ix) : ds i (F+G) z = ds i F z + ds i G z :=
  dx_add (a.space.differentiableAt (by simp)) (b.space.differentiableAt (by simp)) i

theorem ds_mul (i : Ix) : ds i (F*G) z = ds i F z * G z + F z * ds i G z :=
  dx_mul (a.space.differentiableAt (by simp)) (b.space.differentiableAt (by simp)) i

theorem d2_add (i j : Ix) :
    ds i (ds j (F+G)) z = ds i (ds j F) z + ds i (ds j G) z :=
  dx_two_add a.space b.space i j

theorem d2_mul (i j : Ix) :
    ds i (ds j (F*G)) z = ds i (ds j F) z * G z + ds j F z * ds i G z +
      (ds i F z * ds j G z + F z * ds i (ds j G) z) :=
  dx_two_mul a.space b.space i j

theorem rate_add (p : 0 < T) (h : z ∈ slab T) :
    rate T (F+G) z = rate T F z + rate T G z :=
  (a.time.hasDerivWithinAt.add b.time.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc p _ h)

theorem rate_mul (p : 0 < T) (h : z ∈ slab T) :
    rate T (F*G) z = rate T F z * G z + F z * rate T G z :=
  (a.time.hasDerivWithinAt.mul b.time.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc p _ h)

end Smooth

end Ricci5.AtlasHeat
