import Ricci5.KummerCoreArithmetic
import Ricci5.KummerGaugeWeight
import Ricci5.KummerConeShellCoordinates
import Ricci5.KummerPhysicalCubes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A point of an admissible shell has a surface lift whose intrinsic
radius controls the shell scale. The bound includes both boundary faces. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular EHMaximum.RealChart
open Concentration Schauder GaugeWeight

theorem shell_center {P : BackgroundScale} {b : Tip} {i : Bool} {r h : ℝ}
    {a : C2} {x : E} (ad : Admissible P h (.shell b i r a)) (hx : x ∈ closedBall (0:E) h) :
    ∃ y : Resolved, quotientPoint (halfPeriod b + wrap (r • (coord a + x))) = blowdown y ∧
      r ≤ 2 * radiusAt P.a y := by
  let z := location a x
  have hr := P.ha.trans_le ad.1
  obtain ⟨leadB,rad,low,_⟩ := ad.2.2.2 x hx
  have nz : lead i z ≠ 0 := norm_pos_iff.mp (P.ha.trans_le leadB)
  have far : r^2 * flatNorm z < coreRadius^2 := rad.trans_lt (by core_bound)
  obtain ⟨f,hf,_⟩ := kummer_energy P b i hr nz far
  have scaled : lead i (r • z) ≠ 0 := by
    rw [show lead i (r • z) = r • lead i z by cases i <;> rfl]
    exact smul_ne_zero hr.ne' nz
  refine ⟨chartParam b i f,?_,?_⟩
  · have hit : coord z = coord a + x := by
      rw [show z = a + coord.symm x from shell_location a x,map_add,ContinuousLinearEquiv.apply_symm_apply]
    change quotientPoint _ = flatParam b i f.val
    rw [hf,flatParam_encode b i _ scaled]
    change quotientPoint _ = quotientPoint (halfPeriod b + wrap (coord (r • z)))
    rw [map_smul,hit]
  · have fourth_le : (r/2)^4 ≤ fourth P.a (chartParam b i f) := by
      rw [fourth_shell hr b i f z scaled hf,div_pow,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) low 2
      exact (show ((2:ℝ)^4)⁻¹ ≤ flatNorm z ^ 2 from
        le_trans (by norm_num : ((2:ℝ)^4)⁻¹ ≤ (1/2:ℝ)^2) sq).trans
          (le_add_of_nonneg_left (by positivity))
    have root := Real.rpow_le_rpow (by positivity) fourth_le (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ r/2)] at root
    norm_num at root
    unfold radiusAt
    linarith only [root]

end Ricci5.Kummer.RealGeometry
