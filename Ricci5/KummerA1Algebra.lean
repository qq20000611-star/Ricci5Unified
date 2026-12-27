import Ricci5.KummerA1Build
import Ricci5.KummerA1Products

/-! # The filtered algebra of smooth fields with uniform preterminal bounds -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


theorem Reg.const (D : Set Y) (a : ℝ) (k : ℕ) (c : ℝ) : Reg D a k (fun _ => c) := by
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    apply reg_of_order (Smooth.const _ _) (C0.const _ _ _) (fun _ => Kt.const _ _ _)
    intro i n j
    rw [pd_constant]
    exact ih n (by have := cost_one i; omega) _

variable [OpenD D]

theorem Reg.add (f : Reg D a k F) (g : Reg D a k G) : Reg D a k (F+G) := by
  induction k using Nat.strong_induction_on generalizing F G with
  | h k ih =>
    apply reg_of_order (f.smooth.add g.smooth) (f.c.add g.c)
      (fun x => (f.tick x).add (g.tick x))
    intro i n j
    have u : n < k := by have := cost_one i; omega
    exact (ih n u (f.partial i j) (g.partial i j)).congr (f.smooth.padd g.smooth i).symm

theorem Reg.sub (f : Reg D a k F) (g : Reg D a k G) : Reg D a k (F-G) := by
  induction k using Nat.strong_induction_on generalizing F G with
  | h k ih =>
    apply reg_of_order (f.smooth.sub g.smooth) (f.c.sub g.c)
      (fun x => (f.tick x).sub (g.tick x))
    intro i n j
    have u : n < k := by have := cost_one i; omega
    exact (ih n u (f.partial i j) (g.partial i j)).congr (f.smooth.psub g.smooth i).symm

theorem Reg.mul (f : Reg D a k F) (g : Reg D a k G) : Reg D a k (F*G) := by
  induction k using Nat.strong_induction_on generalizing F G with
  | h k ih =>
    apply reg_of_order (f.smooth.mul g.smooth) (f.c.mul g.c)
      (fun x => (f.tick x).mul (g.tick x) f.b g.b)
    intro i n j
    have u : n < k := by have := cost_one i; omega
    exact ((ih n u (f.partial i j) (g.lower u.le)).add
      (ih n u (f.lower u.le) (g.partial i j))).congr (f.smooth.pmul g.smooth i).symm

theorem Reg.neg (f : Reg D a k F) : Reg D a k (-F) := by
  rw [←zero_sub F]
  exact (Reg.const D a k 0).sub f

theorem Reg.smul (f : Reg D a k F) (c : ℝ) : Reg D a k (fun z => c * F z) :=
  (Reg.const D a k c).mul f

theorem Reg.power (f : Reg D a k F) (m : ℕ) : Reg D a k (fun z => (F z)^m) := by
  induction m with
  | zero => simpa only [pow_zero] using Reg.const D a k 1
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul f

end Ricci5.Kummer.AxisChart
