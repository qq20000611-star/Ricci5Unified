import Ricci5.KummerA1Vanish

/-! # First derivatives with one or two orders of vanishing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Vanish.first (v : Vanish (cyl S T R) F) (p : Fraction a)
    (f : Reg (cyl S T R) a (k+1) F) : Loc1 (cyl S T R) a 1 F :=
  ⟨f.smooth,(v.linear f).b zero_le_one,fun i => (f.dx i).c.scale p (by norm_num),
    (f.tick (by omega)).scale (by linarith [p.pos])⟩

theorem Smooth.second_tick (f : Smooth D F) (p : Fraction a) (b : B D (Dt F)) :
    AT D a 2 F := by
  obtain ⟨C,c,u⟩ := b
  refine ⟨C,c,fun z g x m y l h d j e => ?_⟩
  have r : 0 < min h (rad z) := lt_min d g.pos
  have w := (f.restrict g.inside).time (back_convex _) m l e
    (fun _ v => u _ (g.inside (path_in (back_convex _) m l v)))
  have t := short_power (q:=0) r (min_le_right _ _) p.two.le c.le
  rw [Real.rpow_zero,mul_one,Real.rpow_two,show (0:ℝ)+(2-(1+a))=2-1-a by ring] at t
  exact w.trans ((mul_le_mul_of_nonneg_left (back_cut m l j).time c.le).trans (t.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow r.le (min_le_left _ _) p.next.le)
      (mul_nonneg c.le (Real.rpow_nonneg g.pos.le _)))))

structure Flat (D : Set Y) (F : Scalar) : Prop where
  val : Vanish D F
  grad : ∀ i, Vanish D (X i F)

theorem Flat.second (v : Flat (cyl S T R) F) (p : Fraction a)
    (f : Reg (cyl S T R) a (k+2) F) : Loc1 (cyl S T R) a 2 F := by
  have e : Decay (cyl S T R) 2 F := by
    rw [show (2:ℝ)=1+1 by norm_num]
    exact v.val.integrate f.smooth zero_le_one (fun i => (v.grad i).linear (f.dx i))
  refine ⟨f.smooth,e.b (by norm_num),fun i => ?_,f.smooth.second_tick p f.dt.b⟩
  rw [show (2:ℝ)-1=1 by norm_num]
  have l := (v.grad i).first p (f.dx i)
  exact ⟨l.b,l.osc p⟩

end Ricci5.Kummer.AxisChart
