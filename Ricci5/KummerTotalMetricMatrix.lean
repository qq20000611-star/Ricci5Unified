import Ricci5.KummerTotalMetricLocal

/-! # Joint smoothness of the matrix in every fixed tangent chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TotalMetric

set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold
local notation "𝓘₅" => 𝓘(ℝ,Space5)
open Intrinsic (axis back)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘₅ ∞ M]
  {T t : ℝ} {p q x : M} {z : Space5}

variable (g : ChartRicciFlow M T)

open Matrix
open Kummer.Residual (Form)

omit [IsManifold 𝓘₅ ∞ M] in
theorem matrix_form (p : M) :
    ContDiffOn ℝ ∞ (fun u : ℝ × Space5 => Spatial.form (g.metric p u.1 u.2))
      (Ico 0 T ×ˢ (chartAt Space5 p).target) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  simp only [Spatial.apply,mulVec,dotProduct]
  exact ContDiffOn.sum fun i _ => contDiffOn_const.mul
    (ContDiffOn.sum fun j _ => (g.smooth p i j).mul contDiffOn_const)

theorem local_form (p : M) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘₅) 𝓘(ℝ,Form Space5) ∞
      (fun u : ℝ × M => Spatial.form (g.metric p u.1 (chartAt Space5 p u.2)))
      (Ico 0 T ×ˢ (chartAt Space5 p).source) := by
  have c : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘₅) 𝓘(ℝ,ℝ × Space5) ∞
      (fun u : ℝ × M => (u.1,chartAt Space5 p u.2)) (Ico 0 T ×ˢ (chartAt Space5 p).source) :=
    contMDiffOn_fst.prodMk_space ((contMDiffOn_chart (I:=𝓘₅) (n:=∞) (x:=p)).comp
      contMDiffOn_snd (fun _ h => h.2))
  have d := (matrix_form g p).contMDiffOn.comp c (fun _ k => ⟨k.1,(chartAt Space5 p).map_source k.2⟩)
  exact d

end Ricci5.TotalMetric
