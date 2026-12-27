import Ricci5.KummerA1LocalAdd

/-! # Products add the weights in both Hölder seminorms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}


theorem product_weight {r l : ℝ} (u v m n p q : ℝ) (e : 0 < r) :
    (u * r^p) * (n * r^(q-l)) + (m * r^(p-l)) * (v * r^q) =
      (u*n + m*v) * r^(p+q-l) := by
  rw [mul_mul_mul_comm u, mul_mul_mul_comm m, ← Real.rpow_add e, ← Real.rpow_add e,
    show p+(q-l)=p+q-l by ring, show p-l+q=p+q-l by ring, add_mul]

theorem AtScale.mul (f : AtScale D p F) (g : AtScale D q G) : AtScale D (p+q) (F*G) := by
  obtain ⟨U,u,b⟩ := f
  obtain ⟨V,v,c⟩ := g
  refine ⟨U*V,by positivity,fun z t x l => ?_⟩
  rw [Pi.mul_apply,abs_mul,Real.rpow_add t.pos,mul_mul_mul_comm]
  exact mul_le_mul (b z t x l) (c z t x l) (abs_nonneg _) ((abs_nonneg _).trans (b z t x l))

theorem AH.mul (f : AH D a p F) (g : AH D a q G) (x : AtScale D p F) (y : AtScale D q G) :
    AH D a (p+q) (F*G) := by
  obtain ⟨U,u,b⟩ := x
  obtain ⟨V,v,c⟩ := y
  obtain ⟨M,m,s⟩ := f
  obtain ⟨L,l,w⟩ := g
  refine ⟨U*L+M*V,by positivity,fun z t x j y i h d r => ?_⟩
  have k := mul_variation (b z t y i) (c z t x j) (s z t j i d r) (w z t j i d r)
  rw [product_weight _ _ _ _ _ _ t.pos] at k
  exact k

theorem AT.mul (f : AT D a p F) (g : AT D a q G) (x : AtScale D p F) (y : AtScale D q G) :
    AT D a (p+q) (F*G) := by
  obtain ⟨U,u,b⟩ := x
  obtain ⟨V,v,c⟩ := y
  obtain ⟨M,m,s⟩ := f
  obtain ⟨L,l,w⟩ := g
  refine ⟨U*L+M*V,by positivity,fun z t x j y i h d r e => ?_⟩
  have k := mul_variation (b z t y i) (c z t x j) (s z t j i d r e) (w z t j i d r e)
  rw [← sub_add_eq_sub_sub,← sub_add_eq_sub_sub,product_weight _ _ _ _ _ _ t.pos] at k
  rw [← sub_add_eq_sub_sub]
  exact k

theorem Loc0.mul (f : Loc0 D a p F) (g : Loc0 D a q G) : Loc0 D a (p+q) (F*G) :=
  ⟨f.b.mul g.b,f.osc.mul g.osc f.b g.b⟩

end Ricci5.Kummer.AxisChart
