import Ricci5.KummerA2RestPoint

/-! # Scale-sharp spatial Hessian and next-to-top time oscillation bounds -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {T a θ M t B : ℝ} {F : Field} {D : Set Y} {w : Word}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B) (v : Patch r T t D)
include f d v

theorem restOsc (s : HasSpace w) (l : degree w = 2) :
    Osc D (rest r B F w) a (parCost a * restCost * M * t^(1+θ-a)) := by
  have m := f.nn
  have g := v.pos
  have c := restCost_pos
  have b := f.exp.alpha.par
  have h := f.restSpace v.pos s (by omega)
  rw [order_eq l] at h
  have j (i) := f.restSpace v.pos (s.cons (some i)) (by rw [degree_cons,cost]; omega)
  have k := f.restSpace v.pos (s.cons none) (by rw [degree_cons,cost]; omega)
  simp only [order_space,order_time,order_eq l] at j k
  rw [f.rest_eq d s l.le,mul_assoc (parCost a),mul_assoc (parCost a)]
  apply v.osc f.exp.pos (by positivity)
  intro z x y _ u p q e
  exact sum_pair d f.exp.pos f.exp.alpha.lt (by positivity)
    (rest_coherent r f.rough.data) (f.restSum d s l.le) h j k (v.path x q) e p

theorem restTick (s : HasSpace w) (l : degree w = 1) :
    Tick D (rest r B F w) (1+a) (timeCost (1+a) * restCost * M * t^(1+θ-a)) := by
  have m := f.nn
  have g := v.pos
  have c := restCost_pos
  have b := f.exp.alpha.tick
  have h := f.restSpace v.pos s (by omega)
  have k := f.restSpace v.pos (s.cons none) (by rw [degree_cons,cost]; omega)
  simp only [order_time,order_pre (show degree w + 1=2 by omega)] at h k
  rw [f.rest_eq d s (by omega),mul_assoc (timeCost _),mul_assoc (timeCost _)]
  intro z x y _ u p e j
  exact sum_time d f.exp.alpha.next f.exp.alpha.two (by positivity)
    (rest_coherent r f.rough.data) (f.restSum d s (by omega)) h k
    (show r.ρ z.2 ≤ 4*t by linarith [v.radial z x]) e p j
end Weighted

end Ricci5.Kummer.AxisHeat
