import Ricci5.KummerA1SquareJet
import Ricci5.KummerA1Extra

/-! # Polarization preserves the full mixed normal Hessian -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D' : Set Y} {i₁ i₂ : Ix}


theorem Margin.square (m : Margin U V S R) (g : Scale u) (p : Fraction a)
    (f : Reg (cyl U T V) a 2 F) : Extra (cyl S T R) a (squareExt u F) :=
  ⟨(m.sampling g T).square p f,(m.sampling g T).square_dt p f⟩

theorem Margin.cross (m : Margin U V S R) (n : i₁ ≠ 0) (l : i₂ ≠ 0) (p : Fraction a)
    (f : Reg (cyl U T V) a 2 F) : Extra (cyl S T R) a (crossExt i₁ i₂ F) :=
  (((m.square (pair_scale n l) p f).sub (m.square (normal_scale n) p f)).sub
    (m.square (normal_scale l) p f)).smul _

theorem Margin.cross_dx (m : Margin U V S R) (n : i₁ ≠ 0) (l : i₂ ≠ 0) (p : Fraction a)
    (f : Reg (cyl U T V) a 2 F) (i : Ix) (e : z ∈ cyl S T R) :
    X i (crossExt i₁ i₂ F) (axis z) = 0 := by
  have b := (m.square (pair_scale n l) p f).reg.smooth
  have c := (m.square (normal_scale n) p f).reg.smooth
  have d := (m.square (normal_scale l) p f).reg.smooth
  unfold crossExt
  rw [X,((b.sub c).sub d).pscale _ _ (axis_in e),
    (b.sub c).psub d _ (axis_in e),Pi.sub_apply,b.psub c _ (axis_in e),Pi.sub_apply]
  have q := fun {v} (g : Scale v) => (m.sampling g T).square_dx f.smooth i e
  unfold X at q
  simp only [q (pair_scale n l),q (normal_scale n),q (normal_scale l),sub_zero,mul_zero]

theorem Margin.cross_dxx (m : Margin U V S R) (n : i₁ ≠ 0) (l : i₂ ≠ 0) (p : Fraction a)
    (f : Reg (cyl U T V) a 2 F) (i j : Ix) (e : z ∈ cyl S T R) :
    X i (X j (crossExt i₁ i₂ F)) (axis z) =
      (unit (some i) i₁ * unit (some j) i₂ + unit (some j) i₁ * unit (some i) i₂) * F (axis z) := by
  have b := (m.square (pair_scale n l) p f).reg.smooth
  have c := (m.square (normal_scale n) p f).reg.smooth
  have d := (m.square (normal_scale l) p f).reg.smooth
  unfold crossExt
  rw [X,X,((b.sub c).sub d).scale2 _ _ _ (axis_in e),
    (b.sub c).sub2 d _ _ (axis_in e),b.sub2 c _ _ (axis_in e)]
  have q := fun {v} (g : Scale v) => (m.sampling g T).square_dxx f.smooth i j e
  have h : ∀ r, Smooth univ (sp r) := fun _ _ _ => (sp_smooth _).contDiffAt
  unfold X at q
  simp only [q (pair_scale n l),q (normal_scale n),q (normal_scale l)]
  simp only [(h i₁).padd (h i₂) _ (mem_univ _),Pi.add_apply,pd_sp]
  ring

end Ricci5.Kummer.AxisChart
