import Ricci5.KummerA2OperatorPair

/-! # The corrected forcing has the same scaled order as the original tail -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def reduced (r : Radius) (B : ℝ) (F : Field) : Field := F - P (whitney r B F)
def opScaleCost (B θ : ℝ) := 64*operatorCost θ + opPairCost B θ
def reducedCost (B θ : ℝ) := 64 + opScaleCost B θ

theorem opScaleCost_pos (B : ℝ) {θ : ℝ} (p : Fraction θ) : 0 < opScaleCost B θ :=
  add_pos (mul_pos (by norm_num) (operatorCost_pos p)) (opPairCost_pos B p)
theorem reducedCost_pos (B : ℝ) {θ : ℝ} (p : Fraction θ) : 0 < reducedCost B θ :=
  add_pos (by norm_num) (opScaleCost_pos B p)

variable {r : Radius} {D : Set Y} {F : Field} {T t a θ M B : ℝ}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B) (k : T ≤ B^2) (v : Patch r T t D)
include f d k v

theorem operatorScale :
    SourceScale D (P (whitney r B F)) t a θ (opScaleCost B θ * M) := by
  have m := f.nn
  have g := v.pos
  have o := operatorCost_pos f.exp.theta
  have c := opPairCost_pos B f.exp.theta
  constructor
  · intro z x
    apply (f.op_near d ((v.slab x).2.trans k) g (by linarith [v.radial z x])).trans
    unfold opScaleCost
    rw [show operatorCost θ*M*(64*t^(1+θ)) = 64*operatorCost θ*M*t^(1+θ) by ring]
    gcongr; exact le_add_of_nonneg_right c.le
  · apply Osc.mono (M:=opPairCost B θ*M*t^(1+θ-a))
    · apply v.osc f.exp.pos (by positivity)
      exact fun _ x _ l _ p e j => f.operatorPair d k v x l p e j
    unfold opScaleCost; gcongr; exact le_add_of_nonneg_left (by positivity)

theorem reducedScale : SourceScale D (reduced r B F) t a θ (reducedCost B θ * M) := by
  rw [reducedCost,add_mul]
  exact (f.source v).sub (f.operatorScale d k v)
end Weighted

end Ricci5.Kummer.AxisHeat
