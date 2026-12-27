import Ricci5.KummerA1SmallPairs

/-! # Lower-order Hölder bounds from first differences -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


variable {S T R : ℝ}

theorem tick_of_dt (p : Fraction a) (v : Convex ℝ D) (f : Smooth D F)
    (b : B D F) (m : B D (Dt F)) : Kt D a F := by
  obtain ⟨C,c,u⟩ := m
  apply short_tick p c.le b
  intro z x y l h d q j t
  exact (f.time v x l t (fun _ k => u _ (path_in v x l k))).trans
    (mul_le_mul_of_nonneg_left (j.time.trans (small_two p d q)) c.le)

theorem osc_of_grad (p : Fraction a) (f : Smooth (cyl S T R) F)
    (b : B (cyl S T R) F) (m : Kt (cyl S T R) a F)
    (g : ∀ i, B (cyl S T R) (X i F)) : H (cyl S T R) a F := by
  obtain ⟨C,c,u⟩ := m
  obtain ⟨M,d,v⟩ := bdd_family g
  apply short_osc p.pos (C:=5*M+C) (by positivity) b
  intro z x y l h r q j
  have t : (y.1,z.2) ∈ cyl S T R := ⟨l.1,x.2⟩
  have e := f.space (cyl_convex S T R) t l rfl
    (fun _ w i => v i _ (path_in (cyl_convex _ _ _) t l w))
  have k := u x t r ⟨by simpa using r.le,j.time⟩ rfl
  apply (abs_sub_le _ (F (y.1,z.2)) _).trans
  rw [add_mul]
  exact add_le_add (e.trans (mul_le_mul_of_nonneg_left (j.space.trans (small_one p r q))
    (by positivity))) (k.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge r q (by linarith)) c.le))

theorem of_first (p : Fraction a) (f : Smooth (cyl S T R) F)
    (b : B (cyl S T R) F) (g : ∀ i, C0 (cyl S T R) a (X i F))
    (t : Kt (cyl S T R) a F) : Reg (cyl S T R) a 1 F :=
  reg1 f ⟨b,osc_of_grad p f b t (fun i => (g i).b)⟩ t g

theorem of_next (p : Fraction a) (f : Smooth (cyl S T R) F)
    (b : B (cyl S T R) F) (g : ∀ i, Reg (cyl S T R) a (k+1) (X i F))
    (t : Reg (cyl S T R) a k (Dt F)) : Reg (cyl S T R) a (k+2) F := by
  have h := tick_of_dt p (cyl_convex S T R) f b t.b
  exact regNext f ⟨b,osc_of_grad p f b h (fun i => (g i).b)⟩ h g t

end Ricci5.Kummer.AxisChart
