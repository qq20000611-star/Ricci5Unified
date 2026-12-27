import Ricci5.KummerBoltRatePatch

/-! # The normalized chart stays uniformly nondegenerate -/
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

variable [FlatShape]

omit [FlatShape] in
theorem second_coord (m : radiusSq p ≤ 1) : ‖p.2‖ ≤ 1 := by
  have e : 1 ≤ weight p.1 := le_add_of_nonneg_right (Complex.normSq_nonneg _)
  exact (le_mul_of_one_le_right (norm_nonneg _) e).trans m

theorem ring (m : ‖p.1‖ ≤ 1) : AxialRate.Ring (span p) (unit p) := by
  refine ⟨one p,?_,fun k => (normalized p).2 (by linarith)⟩
  rw [Prod.norm_def]
  have e : ‖(unit p).1‖ ≤ 1 := m
  exact (max_le e (second_coord (normalized p).1)).trans (by norm_num)

def spin (V : ALE.Spin) (p : C2) := (span p ^ 2)⁻¹ • V

theorem region (l : magnitude V = 1) (p : C2) :
    EHBolt.momentum (magnitude (spin V p)) (unit p) ∈ Icc (1:ℝ) 2 := by
  have a := pos p
  have j : 1 ≤ (span p)^2 := one_le_pow₀ (one p)
  rw [spin,PeriodFrame.magnitude_scale _ (by positivity),l,mul_one,EHBolt.momentum,
    fibreSquare,←radiusSq_square]
  have u := (normalized p).1
  have v := radiusSq_nonneg (unit p)
  constructor
  · apply Real.le_sqrt_of_sq_le
    rcases (one p).eq_or_lt with h|h
    · rw [←h]; norm_num; positivity
    rw [(normalized p).2 h]; linarith [sq_nonneg ((span p^2)⁻¹)]
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  have k := inv_le_one_of_one_le₀ j
  nlinarith [inv_pos.mpr (sq_pos_of_pos a)]

omit [FlatShape] in
theorem norm_sq (x : E) :
    ‖x‖^2 = height x^2 + (‖(lateral x).1‖^2 + ‖(lateral x).2‖^2) := by
  have l := Outside.norm (lateral x) (height x)
  rw [BaseMetric.split,flatNorm,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at l
  rw [←l,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
    Real.norm_eq_abs,sq_abs]
  rfl

end Ricci5.BoltRate
