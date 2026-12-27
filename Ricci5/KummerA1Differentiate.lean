import Ricci5.KummerA1Transfer

/-! # Differentiating in all moving chart directions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


theorem Scale.along (v : Scale u) (j : Dir) (z : Y) :
    HasDerivAt (fun t => u (line z (dir j) t)) (pd j u z) 0 := by
  simpa using pd_diff v.smooth j z 0

theorem Scale.sample_along (v : Scale u) (f : DifferentiableAt ℝ F (sample u z w)) (j : Dir) :
    HasDerivAt (fun t => F (sample u (line z (dir j) t) w))
      ((clockUnit j - (2 * u z * pd j u z) * w.1) * Dt F (sample u z w) +
        (unit j 0 - pd j u z * sp 0 w) * X 0 F (sample u z w)) 0 := by
  have d := v.along j z
  have p := axis_curve f ((clock_along z j).sub ((d.pow 2).mul_const w.1))
    ((sp_along z j 0).sub (d.mul_const (sp 0 w))) (by simp [sample])
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,line_zero] using! p

variable [OpenD D]

theorem Sampling.avg_dt (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F) :
    EqOn (Dt (avg u K F)) (avg u K (Dt F)) D := by
  intro z j
  apply (s.weighted k f).deriv brick_compact j none
  intro w p
  have h := s.toScale.sample_along (f.diff (s.maps z j w p)) none
  rw [show pd none u = _ from s.toScale.dt] at h
  simpa [clockUnit,unit] using h.const_mul (K w)

theorem Sampling.avg_dx (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (i : Ix) {z : Y} (j : z ∈ D) :
    X i (avg u K F) z =
      unit (some i) 0 * avg u K (X 0 F) z -
      X i u 0 * (avg u (K*sp 0) (X 0 F) z + 2 * u z * avg u (K*time) (Dt F) z) := by
  have a := s.integrable k (f.partial (some 0)) j
  have b := s.integrable k.sigma (f.partial (some 0)) j
  have c := s.integrable k.time (f.partial none) j
  unfold avg
  rw [←integral_const_mul,←integral_const_mul,←integral_add b (c.const_mul _),
    ←integral_const_mul,←integral_sub (a.const_mul _) ((b.fun_add (c.const_mul (2 * u z))).const_mul _)]
  apply (s.weighted k f).deriv brick_compact j (some i)
  intro w p
  have q := (s.toScale.sample_along (f.diff (s.maps z j w p)) (some i)).const_mul (K w)
  convert q using 1
  simp only [clockUnit,reduceCtorEq,↓reduceIte,Pi.mul_apply,time,←s.space i z,X,Dt]
  ring

end Ricci5.Kummer.AxisChart
