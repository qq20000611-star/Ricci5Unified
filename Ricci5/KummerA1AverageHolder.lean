import Ricci5.KummerA1SamplePairs

/-! # Parabolic Hölder bounds for the moving average up to the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D' : Set Y}


theorem Scale.far (s : Scale u) {h : ℝ} (t : Near z y h) (b : 3*h ≤ |u z|)
    {v : ℝ} (j : v ∈ Icc (0:ℝ) 1) : h ≤ |u (path z y v)| := by
  have q := abs_sub_abs_le_abs_sub (u z) (u (path z y v))
  rw [abs_sub_comm (u z) (u _)] at q
  linarith [s.lip z (path z y v),t.space,path_norm z y j]

theorem Sampling.avg_h (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (p : Fraction a) (f : Smooth D' F) (b : H D' a F) : H (cyl S T R) a (avg u K F) := by
  obtain ⟨C,c,hc⟩ := Major.family (fun z _ => by positivity) (s.x_major k f b)
  obtain ⟨M,m,g⟩ := b
  have n := weightNorm_nn K
  apply H.of_bound (C:=weightNorm K*M*17^a + 5*C + weightNorm K*M)
  intro z x y l h d t
  have q : 0 ≤ weightNorm K*M*17^a := by positivity
  have e : 0 ≤ 5*C+weightNorm K*M := by positivity
  by_cases j : |u z| ≤ 3*h
  · have r := s.difference k f x l (C:=M*(17*h)^a) (fun w e =>
      g (s.maps _ x _ e) (s.maps _ l _ e) (by positivity) (s.toScale.near t j e))
    rw [Real.mul_rpow (by norm_num) d.le,←mul_assoc,←mul_assoc] at r
    exact r.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  let v : Y := (z.1,y.2)
  have i : v ∈ cyl S T R := ⟨x.1,l.2⟩
  have a₁ : Near z v h := ⟨t.space,by simpa [v] using sq_nonneg h⟩
  have a₂ : Near v y h := ⟨by simpa [v] using d.le,t.time⟩
  apply (abs_sub_le _ (avg u K F v) _).trans
  have r := s.difference k f i l (C:=M*h^a) (fun w e =>
    g (s.maps _ i _ e) (s.maps _ l _ e) d (s.toScale.still a₂ rfl w))
  have a₃ := (s.smoothAvg k f).space (cyl_convex _ _ _) x i rfl (C:=C*h^(a-1))
    (fun t e b => weight_quot p c.le d (s.toScale.far a₁ (le_of_not_ge j) e)
      (hc b _ (path_in (cyl_convex _ _ _) x i e)))
  have g₃ := a₃.trans (mul_le_mul_of_nonneg_left a₁.space (by positivity))
  rw [mul_assoc,mul_assoc C,weight_step _ d] at g₃
  nlinarith [mul_nonneg q (show 0 ≤ h^a by positivity)]

theorem Sampling.avg_reg0 (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (p : Fraction a) (f : Reg D' a 0 F) : Reg (cyl S T R) a 0 (avg u K F) :=
  reg0 (s.smoothAvg k f.smooth) ⟨s.avg_b k f.b,s.avg_h k p f.smooth f.h⟩

end Ricci5.Kummer.AxisChart
