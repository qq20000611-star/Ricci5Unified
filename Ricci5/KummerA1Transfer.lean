import Ricci5.KummerA1Curve

/-! # Transfer of axial derivatives to the kernel without division at zero scale -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


theorem Sampling.byParts (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (j : z ∈ D) (i : Dir) {r : ℝ} (h : ∀ w ∈ brick,
      pd i (fun v => F (sample u z v)) w = -r * pd i F (sample u z w)) :
    r * avg u K (pd i F) z = avg u (pd i K) F z := by
  have g := k.parts (s.section f j) i
  have e : (∫ w in brick, K w * pd i (fun v => F (sample u z v)) w) =
      -(r * avg u K (pd i F) z) := by
    rw [avg,←integral_const_mul,←integral_neg]
    refine setIntegral_congr_fun brick_meas fun w a => ?_
    rw [h w a]; ring
  exact neg_injective (e.symm.trans g)

theorem Sampling.bySpace (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (j : z ∈ D) : u z * avg u K (X 0 F) z = avg u (X 0 K) F z := by
  refine s.byParts k f j (some 0) (fun w h => ?_)
  simp [sample_pd_right f (s.maps z j w h),unit,clockUnit,X]

theorem Sampling.byTime (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (j : z ∈ D) : (u z)^2 * avg u K (Dt F) z = avg u (Dt K) F z := by
  refine s.byParts k f j none (fun w h => ?_)
  simp [sample_pd_right f (s.maps z j w h),unit,clockUnit,Dt]

theorem Sampling.congr (s : Sampling D D' u) (K : Scalar) (h : EqOn F G D') :
    EqOn (avg u K F) (avg u K G) D := by
  intro z e
  exact setIntegral_congr_fun brick_meas fun w j => by rw [h (s.maps z e w j)]

end Ricci5.Kummer.AxisChart
