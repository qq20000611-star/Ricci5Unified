import Ricci5.KummerA1Add

/-! # Product oscillations and local sum and product rules -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


theorem mul_variation {x y z w u v r s h : ℝ}
    (b : |x| ≤ u) (c : |w| ≤ v) (f : |x-y| ≤ r*h) (g : |z-w| ≤ s*h) :
    |x*z-y*w| ≤ (u*s + r*v)*h := by
  rw [show x*z-y*w = x*(z-w)+(x-y)*w by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul b g (abs_nonneg _) ((abs_nonneg _).trans b))
    (mul_le_mul f c (abs_nonneg _) ((abs_nonneg _).trans f))).trans_eq
  ring

theorem H.mul (f : H D a F) (g : H D a G) (b : B D F) (c : B D G) :
    H D a (F*G) := by
  obtain ⟨R,_,r⟩ := f
  obtain ⟨S,_,s⟩ := g
  obtain ⟨U,_,u⟩ := b
  obtain ⟨V,_,v⟩ := c
  apply H.of_bound (C:=U*S + R*V)
  intro z x y l h p j
  exact mul_variation (u y l) (v z x) (r x l p j) (s x l p j)

theorem Kt.mul (f : Kt D a F) (g : Kt D a G) (b : B D F) (c : B D G) :
    Kt D a (F*G) := by
  obtain ⟨R,_,r⟩ := f
  obtain ⟨S,_,s⟩ := g
  obtain ⟨U,_,u⟩ := b
  obtain ⟨V,_,v⟩ := c
  apply Kt.of_bound (C:=U*S + R*V)
  intro z x y l h p j t
  exact mul_variation (u y l) (v z x) (r x l p j t) (s x l p j t)

theorem C0.mul (f : C0 D a F) (g : C0 D a G) : C0 D a (F*G) :=
  ⟨f.b.mul g.b,f.h.mul g.h f.b g.b⟩

theorem Smooth.padd (f : Smooth D F) (g : Smooth D G) (i : Dir) :
    EqOn (pd i (F+G)) (pd i F + pd i G) D := by
  intro z j
  apply (f.add g).read _ j
  exact (f.along i j).add (g.along i j)

theorem Smooth.psub (f : Smooth D F) (g : Smooth D G) (i : Dir) :
    EqOn (pd i (F-G)) (pd i F - pd i G) D := by
  intro z j
  apply (f.sub g).read _ j
  exact (f.along i j).sub (g.along i j)

theorem Smooth.pmul (f : Smooth D F) (g : Smooth D G) (i : Dir) :
    EqOn (pd i (F*G)) (pd i F * G + F * pd i G) D := by
  intro z j
  apply (f.mul g).read _ j
  simpa only [line_zero] using! (f.along i j).mul (g.along i j)

@[simp] theorem pd_constant (i : Dir) (c : ℝ) : pd i (fun _ => c) = fun _ => 0 := by
  funext z
  exact (Smooth.const univ c).read i (mem_univ z) (hasDerivAt_const 0 c)

end Ricci5.Kummer.AxisChart
