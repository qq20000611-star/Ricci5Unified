import Ricci5.KummerCliffFibre
import Ricci5.KummerReframeRecord

/-! # Dilation of fibre coordinates and covariances -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}
open Outside (duration duration_pos)
open Epoch (input)
variable {θ : ℝ} {u : Space4}
open Kummer.CapScale (dilate)
open Spatial (unit)
open Nonlinear (order)

def includeFibre : Space4 →L[ℝ] E :=
  flat.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℝ C2 ℝ).comp encode.symm.toContinuousLinearMap)

def focus (L : Kummer.Main.Setup) := (Reading.shrink L)⁻¹ • includeFibre

omit [FlatShape] in
theorem embedding (u : Space4) : includeFibre u = flat (encode.symm u,0) := rfl

omit [FlatShape] in
theorem basis_flat (i : Fin 4) : flat (basis i,0) = e i.succ := by
  have k := Epoch.step i.succ
  rw [canonical_side] at k
  exact (placed.symm_apply_eq.mp k).symm

theorem focus_unit (L : Kummer.Main.Setup) (i : Fin 4) :
    focus L (unit i) = (Reading.shrink L)⁻¹ • e i.succ := by
  unfold focus
  rw [smul_apply,embedding]
  exact congrArg ((Reading.shrink L)⁻¹ • ·) (basis_flat i)

theorem focus_value (L : Kummer.Main.Setup) (u : Space4) :
    focus L u = flat ((Reading.shrink L)⁻¹ • encode.symm u,0) := by
  unfold focus
  rw [smul_apply,embedding,←map_smul]
  simp

omit [FlatShape] in
theorem dilate_coordinates (r : ℝ) (u : Space4) :
    encode.symm (axisMap 0 (weights r) u) = dilate r (encode.symm u) := by
  apply Prod.ext
  · apply Complex.ext
    · change axisMap 0 (weights r) u 0 = u 0
      simp [weights,axisMap]
    change axisMap 0 (weights r) u 1 = u 1
    simp [weights,axisMap]
  apply Complex.ext
  · simp only [dilate,Complex.smul_re,smul_eq_mul]
    change axisMap 0 (weights r) u 2 = r^2 * u 2
    simp [weights,axisMap]
  simp only [dilate,Complex.smul_im,smul_eq_mul]
  change axisMap 0 (weights r) u 3 = r^2 * u 3
  simp [weights,axisMap]

theorem dilate_basis (r : ℝ) (i : Fin 4) :
    dilate r (basis i) = weights r i • basis i := by
  fin_cases i <;> simp [dilate,canonical,weights]

theorem shifted_basis (k : 0 < r) (i : Fin 4) :
    CapLens.frame r (e i.succ) = (r⁻¹ * weights r i) • (e i.succ) := by
  rw [←basis_flat,←map_smul,Prod.smul_mk,smul_zero,
    show (r⁻¹ * weights r i) • basis i = r⁻¹ • dilate r (basis i) by
      rw [dilate_basis,smul_smul]]
  rw [← BaseMetric.split (CapLens.frame r (flat (basis i,0))),
    (CapLens.tangent k _).1,(CapLens.tangent k _).2]
  simp only [lateral,height,flat.symm_apply_apply]

theorem assign_scaled (k : 0 < r) (h : Fibre) (i j : Fin 4) :
    assign (CapLens.frame r) h (key i.succ j.succ) =
      (r^2)⁻¹ * (weights r i * weights r j * h (key i.succ j.succ)) := by
  rw [assign_key,shifted_basis k,shifted_basis k,←ProductAtlas.value_e h i.succ j.succ]
  simp only [ProductAtlas.value,map_smul,smul_apply,smul_eq_mul]
  field_simp

end Ricci5.Cliff
