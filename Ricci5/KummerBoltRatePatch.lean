import Ricci5.KummerBoltHeatComparison

/-! # Bounded angular charts at the natural radial scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
open Kummer.PeriodFrame (magnitude)
open CapScale (dilate)
open AxialRate (velocity accel)
open CapLimit (place jac Model)
variable {V : ALE.Spin} {x y : E} {p q : C2} {Q r s t u a b M T : ℝ}
   {d : Bool} {F : Fibre} {U : Bool → J → Field} {z : Y}

def span (p : C2) := max 1 (Real.sqrt (radiusSq p))
def unit (p : C2) := dilate (span p)⁻¹ p

theorem one (p : C2) : 1 ≤ span p := le_max_left _ _
theorem pos (p : C2) : 0 < span p := zero_lt_one.trans_le (one p)

theorem recover (p : C2) : p = dilate (span p) (unit p) := by
  rw [unit,Reframe.dilate_comp,mul_inv_cancel₀ (pos p).ne']
  simp [dilate]

variable [FlatShape]

theorem normalized (p : C2) : radiusSq (unit p) ≤ 1 ∧
    (1 < span p → radiusSq (unit p) = 1) := by
  have k : radiusSq p = (span p)^2 * radiusSq (unit p) :=
    (congrArg radiusSq (recover p)).trans (CapScale.dilate_radius _ _)
  have l : radiusSq p ≤ span p^2 :=
    (Real.sq_sqrt (radiusSq_nonneg p)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  rw [k] at l
  have e := sq_pos_of_pos (pos p)
  refine ⟨le_of_mul_le_mul_left (by simpa using l) e, fun h => ?_⟩
  have a : span p = Real.sqrt (radiusSq p) := max_eq_right (not_lt.mp
    (fun b => h.not_ge (max_eq_left b.le).le))
  have q := congrArg (fun x : ℝ => x^2) a
  rw [Real.sq_sqrt (radiusSq_nonneg _)] at q
  exact mul_left_cancel₀ e.ne' (k.symm.trans (q.symm.trans (mul_one _).symm))

end Ricci5.BoltRate
