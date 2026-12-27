import Ricci5.KummerA1AverageBounds

/-! # Comparing samples close to the axis and at a fixed spatial point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


variable {h : ℝ}

theorem axis_near (t : Near z y h) : Near (axis z) (axis y) h := by
  refine ⟨?_,t.time⟩
  change ‖axisPt (sp 0 y)-axisPt (sp 0 z)‖ ≤ h
  rw [←axis_sub,axis_norm]
  exact (sp_gap _ _ _).trans t.space

theorem Scale.same (s : Scale u) (e : y.2=z.2) : u y = u z := by
  simpa [e,sub_eq_zero] using s.lip z y

theorem Scale.near (s : Scale u) (t : Near z y h) (v : |u z| ≤ 3*h)
    (b : w ∈ brick) : Near (sample u z w) (sample u y w) (17*h) := by
  refine (((sample_near z b (u:=u)).symm.join (axis_near t)).join
    (sample_near y b (u:=u))).mono ?_
  linarith [s.lip z y,t.space,abs_sub_abs_le_abs_sub (u y) (u z)]

theorem Scale.clock (s : Scale u) (e : y.2=z.2) (w : Y) :
    (sample u y w).2 = (sample u z w).2 := by simp [sample,s.same e,sp,e]

theorem Scale.still (s : Scale u) (t : Near z y h) (e : y.2=z.2)
    (w : Y) : Near (sample u z w) (sample u y w) h := by
  refine ⟨by simpa [s.clock e] using t.nn,?_⟩
  simpa [sample,s.same e] using t.time

theorem Sampling.difference (s : Sampling D D' u) (k : Weight K)
    (f : Smooth D' F) (x : z ∈ D) (l : y ∈ D) {C : ℝ}
    (b : ∀ w ∈ brick, |F (sample u y w)-F (sample u z w)| ≤ C) :
    |avg u K F y - avg u K F z| ≤ weightNorm K * C := by
  rw [avg,avg,←integral_sub (s.integrable k f l) (s.integrable k f x)]
  simpa only [mul_sub] using k.bound (g:=fun w => F (sample u y w)-F (sample u z w)) b

theorem Sampling.avg_tick (s : Sampling D D' u) (k : Weight K)
    (f : Smooth D' F) (t : Kt D' a F) : Kt D a (avg u K F) := by
  obtain ⟨C,_,g⟩ := t
  apply Kt.of_bound (C:=weightNorm K*C)
  intro z x y l h d p e
  rw [mul_assoc]
  exact s.difference k f x l fun w j =>
    g (s.maps _ x _ j) (s.maps _ l _ j) d (s.toScale.still p e w) (s.toScale.clock e _)

end Ricci5.Kummer.AxisChart
