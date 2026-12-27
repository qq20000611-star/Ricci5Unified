import Ricci5.KummerRoughTail
import Mathlib.Analysis.Matrix.Order

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Normalize any positive definite limiting matrix by one constant
linear coordinate change. The source coordinates are changed by B,
and covectors in the new coordinates are multiplied by B⁻ᵀ. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix ChartCompactness
abbrev Square := CoordinateMatrix 4

def act (B : Square) : E →L[ℝ] E := (Matrix.toLin' B).toContinuousLinearMap

theorem act_apply (B : Square) (x : E) : act B x=B *ᵥ x := rfl

def frameMetric (B : Square) (g : MetricField) (x : E) : Square :=
  (B⁻¹)ᵀ * g (act B⁻¹ x) * B⁻¹

def frameForm (B : Square) (v : E → E) (x : E) : E :=
  act (B⁻¹)ᵀ (v (act B⁻¹ x))

variable {B A : Square}

open scoped MatrixOrder in
theorem exists_frame (h : A.PosDef) : ∃ B : Square, IsUnit B.det ∧ A=Bᵀ*B := by
  obtain ⟨B,hB,e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp h.isStrictlyPositive
  refine ⟨B,(Matrix.isUnit_iff_isUnit_det B).mp hB,?_⟩
  change A=Bᴴ*B at e
  simpa using! e

theorem frame_identity (hB : IsUnit B.det) (e : A=Bᵀ*B) :
    (B⁻¹)ᵀ * A * B⁻¹ = 1 := by
  rw [e,← mul_assoc,← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ hB,
    Matrix.transpose_one,one_mul,Matrix.mul_nonsing_inv _ hB]

theorem frame_point (hB : IsUnit B.det) (x : E) : act B⁻¹ (act B x) = x := by
  rw [act_apply,act_apply,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hB,Matrix.one_mulVec]

theorem frame_recover (hB : IsUnit B.det) (v : E → E) (x : E) :
    act Bᵀ (frameForm B v (act B x))=v x := by
  rw [frameForm,frame_point hB,act_apply,act_apply,Matrix.mulVec_mulVec,
    ←Matrix.transpose_mul,Matrix.nonsing_inv_mul _ hB,Matrix.transpose_one,Matrix.one_mulVec]

theorem frame_limit {g : ℕ → MetricField} {p : E}
    (hB : IsUnit B.det) (e : A=Bᵀ*B) (lim : Tendsto (fun n => g n p) atTop (𝓝 A)) :
    Tendsto (fun n => frameMetric B (g n) (act B p)) atTop (𝓝 1) := by
  simp only [frameMetric,frame_point hB]
  rw [← frame_identity hB e]
  exact (tendsto_const_nhds.mul lim).mul tendsto_const_nhds

theorem center_converges {g : ℕ → MetricField} {p : E}
    (lim : Tendsto (fun n => g n p) atTop (𝓝 1)) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop, AtCenter (g n) 1 p ε := by
  have ri : ContinuousAt (Ring.inverse : ℝ → ℝ) (1:Square).det := by
    rw [show (Ring.inverse : ℝ → ℝ)=Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (by simp)
  have inv : Tendsto (fun n => (g n p)⁻¹) atTop (𝓝 (1:Square)⁻¹) :=
    (continuousAt_matrix_inv 1 ri).tendsto.comp lim
  rw [inv_one] at inv
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  have z : Tendsto (fun n => (g n p)⁻¹ i k) atTop (𝓝 ((1:Square) i k)) :=
    (continuous_id.matrix_elem i k).continuousAt.tendsto.comp inv
  filter_upwards [Metric.tendsto_nhds.mp z ε he] with n hn
  simpa only [one_mul,Real.dist_eq,Matrix.one_apply] using! hn.le

end SecondOrder
end Ricci5.Kummer.Schauder
