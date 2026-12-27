import Ricci5.KummerA2AnnularCosts

/-! # Scaled control of all order-two derivatives via the corrected equation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {T a θ M N t B : ℝ} {F G : Field} {D : Set Y} {w : Word}

theorem SourceScale.mono (h : SourceScale D F t a θ M) (g : 0 < t) (p : M ≤ N) :
    SourceScale D F t a θ N :=
  ⟨h.sup.mono (mul_le_mul_of_nonneg_right p (by positivity)),
    h.osc.mono (mul_le_mul_of_nonneg_right p (by positivity))⟩

theorem SourceScale.add (h : SourceScale D F t a θ M) (g : SourceScale D G t a θ N) :
    SourceScale D (F+G) t a θ (M+N) := by
  constructor <;> rw [add_mul]
  · exact h.sup.add g.sup
  · exact h.osc.add g.osc

theorem source_sum {U : Ix → Field} (h : ∀ i, SourceScale D (U i) t a θ M) :
    SourceScale D (fun z => ∑ i, U i z) t a θ (5*M) := by
  constructor <;> rw [mul_assoc]
  · exact bdd_sum (fun i => (h i).sup)
  · exact osc_sum (fun i => (h i).osc)

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B) (v : Patch r T t D)
include f d v

theorem secondScale (s : HasSpace w) (l : degree w = 2) :
    SourceScale D (rest r B F w) t a θ (secondCost a * M) := by
  have m := f.nn
  have g := v.pos
  have c := mul_pos f.exp.alpha.par restCost_pos
  have b := restSumCost_pos f.exp.pos
  constructor
  · intro z x
    apply (f.secondBound d g (show r.ρ z.2 ≤ 4*t by linarith [v.radial z x]) s l).trans
    unfold secondCost; gcongr; exact le_add_of_nonneg_right c.le
  exact (f.restOsc d v s l).mono (by unfold secondCost; gcongr; exact le_add_of_nonneg_left b.le)

theorem velocityScale (k : T ≤ B^2) :
    SourceScale D (rest r B F dt) t a θ (velocityCost B a θ * M) := by
  rw [rest_dt,velocityCost,add_mul,mul_assoc 5]
  exact (f.reducedScale d k v).add (source_sum (U:=fun i => rest r B F (second i))
    (fun i => f.secondScale d v (second_space i) (degree_second i)))

theorem topScale (k : T ≤ B^2) (l : degree w = 2) :
    SourceScale D (rest r B F w) t a θ (annularCost B a θ * M) := by
  rcases second_order l with rfl|s
  · exact (f.velocityScale d v k).mono v.pos (mul_le_mul_of_nonneg_right
      (f.exp.annular B _ (.inl rfl)) f.nn)
  exact (f.secondScale d v s l).mono v.pos
    (mul_le_mul_of_nonneg_right (f.exp.second_price B) f.nn)
end Weighted

end Ricci5.Kummer.AxisHeat
