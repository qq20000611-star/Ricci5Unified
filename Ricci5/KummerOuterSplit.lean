import Ricci5.KummerA2Projection
import Ricci5.KummerA2Approx
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Measure-preserving transverse coordinates at a punctured axis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

abbrev N := EuclideanSpace ℝ (Fin 4)

def off : E →L[ℝ] N := LinearMap.toContinuousLinearMap {
  toFun := fun x => WithLp.toLp 2 fun i : Fin 4 => x i.succ
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

@[simp] theorem off_apply (x : E) (i : Fin 4) : off x i = x i.succ := rfl

theorem off_norm (x : E) : ‖off x‖ = ‖normalPart x‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2 (normalPart x)]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp [normal_apply]

theorem off_bound (x : E) : ‖off x‖ ≤ ‖x‖ := (off_norm x).trans_le (normal_norm _)

def split : Y ≃ᵐ ℝ × ℝ × N :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (((MeasurableEquiv.toLp 2 (Ix → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (4+1) => ℝ) 0)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))))

theorem split_eq (y : Y) : split y = (y.1,y.2 0,off y.2) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext i
  change y.2 ((0 : Fin 5).succAbove i) = y.2 i.succ
  rw [Fin.succAbove_zero]

theorem split_volume : MeasurePreserving split :=
  (MeasurePreserving.id volume).prod (((MeasurePreserving.id volume).prod
    (PiLp.volume_preserving_toLp (Fin 4))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (4+1) => ℝ) 0).comp
        (PiLp.volume_preserving_ofLp Ix)))

def radius (v : N) (y : Y) := ‖off y.2 - v‖

@[fun_prop] theorem radius_cont (v : N) : Continuous (radius v) := by
  unfold radius; fun_prop

theorem radius_nonneg (v : N) (y : Y) : 0 ≤ radius v y := norm_nonneg _

theorem radius_bound (y : Y) : radius 0 y ≤ ‖y‖ := by
  simpa only [radius,sub_zero] using (off_bound y.2).trans (norm_snd_le y)

theorem radius_delta (y : Y) (h : 0 < b) :
    radius 0 (y - δ b z) = b * radius (b⁻¹ • off y.2) z := by
  simp only [radius,sub_zero,Prod.snd_sub,δ,map_sub,map_smul]
  rw [norm_sub_rev,← norm_smul_of_nonneg h.le,smul_sub,smul_inv_smul₀ h.ne']

end Ricci5.Outer
