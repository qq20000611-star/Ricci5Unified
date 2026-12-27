import Ricci5.KummerA1ScaledDerivative
import Ricci5.KummerA1Major

/-! # Hölder gain from a cancellation in the kernel -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


theorem osc_zero {M h : ℝ} (g : Osc D F a M) (x : z ∈ D) (l : y ∈ D)
    (d : 0 ≤ h) (j : Near z y h) (m : 0 ≤ M) : |F y - F z| ≤ M*h^a := by
  rcases d.eq_or_lt with e|e
  · subst h
    have v := j.space
    have t := j.time
    have r : y = z := Prod.ext (by simpa [sub_eq_zero] using t)
      (by simpa [sub_eq_zero] using v)
    rw [r,sub_self,abs_zero]
    positivity
  exact g x l e j

theorem Sampling.avg_b (s : Sampling D D' u) (k : Weight K) (b : B D' F) :
    B D (avg u K F) := by
  obtain ⟨M,_,q⟩ := b
  exact B.of_bound (C:=weightNorm K*M) fun z e =>
    k.bound (fun w j => q _ (s.maps z e w j))

theorem Sampling.residual (s : Sampling D D' u) (k : Weight K)
    (f : Smooth D' F) (g : H D' a F) :
    Major D (fun z => |u z|^a)
      (fun z => avg u K F z - (∫ w in brick, K w)*F (axis z)) := by
  obtain ⟨M,m,q⟩ := g
  have := weightNorm_nn K
  refine Major.of (C:=weightNorm K*(M*2^a)) (by positivity) (fun z e => ?_)
    (fun z _ => by positivity)
  have l := k.bound (g:=fun w => F (sample u z w)-F (axis z)) (C:=M*(2*|u z|)^a)
    (fun w j => osc_zero q (s.axisIn z e) (s.maps z e w j) (by positivity)
      (sample_near _ j) m.le)
  rw [avg,←integral_mul_const,←integral_sub (s.integrable k f e)
    (k.integrable.mul_const (F (axis z)))]
  simp only [mul_sub,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _),←mul_assoc] at l
  simpa only [←mul_assoc] using l

theorem Sampling.cancel (s : Sampling D D' u) (k : Weight K)
    (f : Smooth D' F) (g : H D' a F) (i : Dir) :
    Major D (fun z => |u z|^a) (avg u (pd i K) F) := by
  simpa only [k.cancel i,zero_mul,sub_zero] using s.residual (k.partial i) f g

end Ricci5.Kummer.AxisChart
