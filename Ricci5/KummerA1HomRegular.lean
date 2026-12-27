import Ricci5.KummerA1HomSpace

/-! # Full parabolic regularity for supported self-similar profiles -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

theorem Hom.dt (f : Hom d F) : Hom (d-2) (Dt F) := by
  simpa only [cost,Nat.cast_ofNat] using f.deriv none

theorem Hom.reg (p : Fraction a) (f : Hom (n+a) F) : Reg unitCyl a n F := by
  have k : unitCyl ⊆ past := fun _ e => in_past e
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    have u := f.smooth.restrict k
    have b := f.b (by linarith [p.pos, Nat.cast_nonneg (α:=ℝ) n])
    match n with
    | 0 =>
      rw [Nat.cast_zero,zero_add] at f
      exact reg0 u ⟨b,(f.holder p).restrict k⟩
    | 1 =>
      rw [Nat.cast_one] at f
      obtain ⟨C,c,t⟩ := f.time p.next p.two.le
      refine of_first p u b ?_ ⟨C,c,t.restrict k⟩
      intro i
      exact (ih 0 (by decide) (F:=X i F) (by simpa using f.dx i)).c
    | n+2 =>
      apply of_next p u b
      · intro i
        apply ih (n+1) (by omega)
        convert f.dx i using 1
        push_cast
        ring
      apply ih n (by omega)
      convert f.dt using 1
      push_cast
      ring

end Sharp

end Ricci5.Kummer.AxisChart
