import Ricci5.KummerA2GradientDecay
import Ricci5.KummerA2BoxForcing

/-! # Local Hölder bound for the source induced by the reconstruction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def opPairCost (B θ : ℝ) := 5 * gradCost B θ + 6 * whitneyCost B θ
theorem opPairCost_pos (B : ℝ) {θ : ℝ} (p : Fraction θ) : 0 < opPairCost B θ :=
  add_pos (mul_pos (by norm_num) (gradCost_pos B p))
    (mul_pos (by norm_num) (whitneyCost_pos B p))

variable {r : Radius} {D : Set Y} {F : Field} {T t h a θ M B : ℝ} {z y : Y}

theorem Weighted.operatorPair (f : Weighted r T a θ M F) (d : 0 < B) (k : T ≤ B^2)
    (v : Patch r T t D) (x : z ∈ D) (l : y ∈ D) (p : 0 < h) (e : h ≤ t/4) (j : Near z y h) :
    |P (whitney r B F) y - P (whitney r B F) z| ≤
      opPairCost B θ * M * t^(1+θ-a) * h^a := by
  have m := f.nn
  have g := v.pos
  have u := f.rebuild d
  have c := gradCost_pos B f.exp.theta
  have b := whitneyCost_pos B f.exp.theta
  have q : h ≤ t := by linarith
  have a₁ := space_mean (D:=gradientP (whitney r B F))
    (C:=gradCost B θ*M*t^θ) (t:=y.1)
    (fun i => u.jets.derivativeP i _ trivial) (by positivity) j.space
    (fun i w s => f.grad_near (z:=(y.1,w)) d ((v.slab l).2.trans k) g (v.path x e w s) i)
  rw [Prod.mk.eta] at a₁
  have a₂ := operator_tick u.estimates (z:=z) (y:=(y.1,z.2)) trivial trivial p
    ⟨by simpa using p.le,j.time⟩ rfl
  have c₁ := mul_le_mul_of_nonneg_left (hold_space f.exp p q)
    (show 0 ≤ 5 * gradCost B θ * M by positivity)
  have c₂ := mul_le_mul_of_nonneg_left (hold_time f.exp p q)
    (show 0 ≤ 6 * whitneyCost B θ * M by positivity)
  apply (abs_sub_le _ (P (whitney r B F) (y.1,z.2)) _).trans
  unfold opPairCost
  linarith

end Ricci5.Kummer.AxisHeat
