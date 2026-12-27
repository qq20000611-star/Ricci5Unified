import Ricci5.KummerBootstrapTime

/-! # Full Fréchet derivative of a parabolic germ, including the time faces -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

open ContinuousLinearMap

def df (T : ℝ) (F : Field) (z : Y) : Y →L[ℝ] ℝ :=
  rate T F z • fst ℝ ℝ E + ∑ i, ds i F z • (EuclideanSpace.proj i).comp (snd ℝ ℝ E)

theorem df_apply (T : ℝ) (F : Field) (z w : Y) :
    df T F z w = rate T F z * w.1 + fderiv ℝ (slice F z.1) z.2 w.2 := by
  simpa [df,ds] using congrArg (rate T F z * w.1 + ·)
    (vec_expand (fderiv ℝ (slice F z.1) z.2) w.2).symm

theorem joint (m : z ∈ slab T) (k : Fraction α) (a : Second T α F z) :
    HasFDerivWithinAt F (df T F z) (slab T) z := by
  have r := a.value.near.self_of_nhdsWithin m
  have h := hasFDerivAt_iff_isLittleO.mp (DifferentiableAt.hasFDerivAt r)
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε p
  have o : 0 < ε/2 := half_pos p
  have c : Tendsto (@Prod.snd ℝ E) (𝓝[slab T] z) (𝓝 z.2) := continuous_snd.continuousWithinAt
  filter_upwards [time_remainder m k a o,c.eventually (h.def o)] with y u v
  change ‖F (z.1,y.2)-F z - fderiv ℝ (slice F z.1) z.2 (y.2-z.2)‖ ≤ ε/2 * ‖y.2-z.2‖ at v
  simp only [df_apply,Prod.fst_sub,Prod.snd_sub]
  rw [show F y - F z - (rate T F z * (y.1 - z.1) + fderiv ℝ (slice F z.1) z.2 (y.2-z.2)) =
      (F y - F (z.1,y.2) - rate T F z * (y.1-z.1)) +
      (F (z.1,y.2)-F z - fderiv ℝ (slice F z.1) z.2 (y.2-z.2)) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add u v).trans
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) o.le)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) o.le)).trans_eq (by ring)

end Ricci5.Bootstrap
