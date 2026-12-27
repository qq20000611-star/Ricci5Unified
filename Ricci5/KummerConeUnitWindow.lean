import Ricci5.KummerUniformCoercivity
import Ricci5.KummerAnnularProfiles

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform coefficient windows at the center of a cone chart.
The density estimate holds on every positive radius. Rescaling first
keeps its cutoff error independent of the lifted chart radius. -/
namespace Ricci5.Kummer.RealGeometry
open Concentration Annular

theorem cone_density_window :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {P : BackgroundScale} {r b : ℝ}, SmallScale P ε →
      0 < r → 0 < b →
      densityN ((P.a/r)^4) (r^2/P.S) b ∈ Set.Icc (1/2:ℝ) 2 := by
  obtain ⟨M, hm, slope⟩ := Radial.exists_derivative_bound
  have pos : 0 < 1+M := by positivity
  refine ⟨1/(1+M), one_div_pos.mpr pos, ?_⟩
  intro P r b small hr hb
  let t := P.a^2/P.S
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) P.hS.le
  have low : t*(1+M) < 1 := (lt_div_iff₀ pos).mp small.2.2
  have t1 : t ≤ 1 := by linarith only [low, mul_nonneg ht hm]
  have tM : t*M ≤ 1 := by linarith only [low, ht]
  have err : P.a^4*M/(2*P.S^2) ≤ 1/2 := by
    calc
      _ = t*(t*M)/2 := by unfold t; ring
      _ ≤ 1/2 := div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (mul_nonneg ht hm) t1).trans tM) (by norm_num)
  rw [← (Annular.rescale hr P.hS P.a b).2]
  have bound := Radial.density_error P.a M P.hS (mul_pos (sq_pos_of_pos hr) hb) hm slope
  obtain ⟨lo,hi⟩ := abs_le.mp (bound.trans err)
  constructor <;> linarith only [lo,hi]

theorem cone_unit_window :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {P : BackgroundScale} {r : ℝ}, SmallScale P ε → P.a ≤ r →
      momentumN ((P.a/r)^4) (r^2/P.S) 1 ∈ Set.Icc (1:ℝ) 2 ∧
      densityN ((P.a/r)^4) (r^2/P.S) 1 ∈ Set.Icc (1/2:ℝ) 2 := by
  obtain ⟨ε, hε, bounds⟩ := cone_density_window
  refine ⟨ε, hε, ?_⟩
  intro P r small le
  have hr := P.ha.trans_le le
  refine ⟨?_, bounds small hr one_pos⟩
  have t := div_nonneg P.ha.le hr.le
  have lt : (P.a/r)^4 ≤ 1 := pow_le_one₀ t ((div_le_one hr).mpr le)
  let s := r^2/P.S * 1
  have lower := mul_nonneg (pow_nonneg t 4) (Radial.cutoff_nonneg s)
  have upper := mul_le_mul lt (Radial.cutoff_le_one s) (Radial.cutoff_nonneg s) zero_le_one
  rw [momentumN]
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_right lower
  · refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    unfold s at upper
    linarith only [upper]

end Ricci5.Kummer.RealGeometry
