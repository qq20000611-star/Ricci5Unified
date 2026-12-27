import Ricci5.KummerMarkedDerivativeCubes
import Ricci5.KummerGaugeWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The annulus condition enforces radius comparison at every evaluation
point, including points far from the center of a test cube. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder
open RealGeometry.GaugeWeight

variable {P : BackgroundScale} {y : Resolved} {r h : ℝ} {b : Tip} {s : Bool} {z : C2} {x : E}

theorem shell_radius_at (valid : Admissible P h (.shell b s r z)) (hx : x ∈ closedBall (0:E) h)
    (hy : AtCoordinate P y x (.shell b s r z))
    (low : 1/2 ≤ flatNorm (location z x)) (high : flatNorm (location z x) ≤ 2) :
    r/2 ≤ radiusAt P.a y ∧ radiusAt P.a y ≤ 2*r := by
  obtain ⟨q,rfl,he⟩ := hy
  have hr : 0 < r := P.ha.trans_le valid.1
  have hl : lead s (r • location z x) ≠ 0 := by
    rw [show lead s (r • location z x) = r • lead s (location z x) by cases s <;> rfl]
    exact smul_ne_zero hr.ne' (norm_pos_iff.mp (P.ha.trans_le (valid.2.2.2 x hx).1))
  have ratio := (div_le_one hr).mpr valid.1
  have small := pow_le_pow_left₀ (div_pos P.ha hr).le ratio 4
  let t := (P.a/r)^4+(flatNorm (location z x))^2
  have tl : (1/2:ℝ)^4 ≤ t := by
    dsimp [t]
    nlinarith [pow_nonneg (div_pos P.ha hr).le 4]
  have th : t ≤ 2^4 := by
    dsimp [t]
    nlinarith
  have lo : (r/2)^4 ≤ fourth P.a (chartParam b s q) := by
    rw [fourth_shell hr b s q (location z x) hl he.symm]
    rw [show (r/2)^4 = r^4 * (1/2:ℝ)^4 by ring]
    exact mul_le_mul_of_nonneg_left tl (by positivity)
  have hi : fourth P.a (chartParam b s q) ≤ (2*r)^4 := by
    rw [fourth_shell hr b s q (location z x) hl he.symm,mul_comm (2:ℝ),mul_pow]
    exact mul_le_mul_of_nonneg_left th (by positivity)
  have a := Real.rpow_le_rpow (pow_nonneg (half_pos hr).le 4) lo (by norm_num : (0:ℝ) ≤ 1/4)
  have c := Real.rpow_le_rpow (fourth_pos P.ha _).le hi (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul (half_pos hr).le] at a
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*r)] at c
  norm_num at a c
  exact ⟨a,c⟩

/-- The revised admissibility test alone suffices. The constants do
not depend on the cutoff, chart, center, or observation point. -/
theorem Admissible.shell_radius (valid : Admissible P h (.shell b s r z))
    (hx : x ∈ closedBall (0:E) h) (hy : AtCoordinate P y x (.shell b s r z)) :
    r/2 ≤ radiusAt P.a y ∧ radiusAt P.a y ≤ 2*r := by
  obtain ⟨_,_,lo,hi⟩ := valid.2.2.2 x hx
  exact shell_radius_at valid hx hy lo hi

end Ricci5.Kummer.Concentration
