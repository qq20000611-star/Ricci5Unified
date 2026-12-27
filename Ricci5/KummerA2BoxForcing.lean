import Ricci5.KummerA2TubePackets
import Ricci5.KummerA2Patch

/-! # Recovering scale-dependent source norms inside the smaller boxes -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {D : Set Y} {F : Field} {T t h a θ M : ℝ}

structure SourceScale (D : Set Y) (F : Field) (t a θ M : ℝ) : Prop where
  sup : Bdd D F (M * t^(1+θ))
  osc : Osc D F a (M * t^(1+θ-a))

theorem SourceScale.sub {G : Field} {N : ℝ}
    (h : SourceScale D F t a θ M) (g : SourceScale D G t a θ N) :
    SourceScale D (F-G) t a θ (M+N) := by
  constructor <;> rw [add_mul]
  · exact h.sup.sub g.sup
  · exact h.osc.sub g.osc

theorem Weighted.source (f : Weighted r T a θ M F) (v : Patch r T t D) :
    SourceScale D F t a θ (64*M) := by
  have d := v.pos
  have m := f.nn
  constructor
  · intro z x
    have q := (Real.rpow_le_rpow (r.nn z.2) (show r.ρ z.2 ≤ 8*t by
      linarith [v.radial z x]) f.exp.source.le).trans (eight_bound f.exp.theta.two.le d)
    rw [mul_comm 64, mul_assoc M]
    exact (f.point z).trans (mul_le_mul_of_nonneg_left q m)
  apply v.osc f.exp.pos (by positivity)
  intro z x y l h p j k
  have q := (Real.rpow_le_rpow (add_nonneg (r.nn z.2) p.le)
    (show r.ρ z.2 + h ≤ 8*t by linarith [v.radial z x]) f.exp.weight.le).trans
      (eight_bound (by linarith [f.exp.lt,f.exp.pos]) d)
  rw [mul_comm 64, mul_assoc M]
  exact (f.pair (v.slab x) (v.slab l) p k).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q m) (by positivity))

theorem hold_time (f : Gap a θ) (p : 0 < h) (j : h ≤ t) :
    h^(1+θ) ≤ t^(1+θ-a)*h^a := by
  rw [source_split p θ a]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow p.le j f.weight.le) (by positivity)

theorem hold_space (f : Gap a θ) (p : 0 < h) (j : h ≤ t) :
    t^θ * h ≤ t^(1+θ-a)*h^a := by
  have g := p.trans_le j
  have v := Real.rpow_le_rpow p.le j (sub_nonneg.mpr f.alpha.lt.le)
  rw [show (1:ℝ)+θ-a = θ+(1-a) by ring,Real.rpow_add g,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := mul_le_mul_of_nonneg_right v (show 0 ≤ h^a by positivity)
  rwa [←Real.rpow_add p,sub_add_cancel,Real.rpow_one] at e

end Ricci5.Kummer.AxisHeat
