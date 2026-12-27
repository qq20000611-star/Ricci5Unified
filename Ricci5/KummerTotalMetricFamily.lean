import Ricci5.KummerTotalMetricJoint

/-! # Realization as a family of smooth Riemannian metrics on the original manifold -/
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

def slice (k : t ∈ Ico 0 T) : SmoothRiemannianMetric 𝓘₅ M where
  inner := inner g t
  symm := symm g k
  pos := pos g k
  isVonNBounded x := Geometry.posDef_isVonNBounded _ (pos g k x)
  contMDiff := by
    have i : ContMDiff 𝓘₅ (𝓘(ℝ,ℝ).prod 𝓘₅) ∞ (fun x : M => (t,x)) :=
      contMDiff_const.prodMk contMDiff_id
    have r := (joint g).comp i.contMDiffOn
      (show MapsTo (fun x : M => (t,x)) univ (Ico 0 T ×ˢ univ) from
        fun x _ => ⟨k,mem_univ _⟩)
    exact contMDiffOn_univ.mp r

variable (h : 0 < T)

/-- Outside the interval of definition use the initial metric to supply a total function. -/
def family (t : ℝ) : SmoothRiemannianMetric 𝓘₅ M := by
  classical
  exact if k : t ∈ Ico 0 T then slice g k else slice g (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,h⟩)

theorem within (k : t ∈ Ico 0 T) : family g h t = slice g k := by
  unfold family
  exact dite_eq_left k

theorem read (t : ℝ) (k : t ∈ Ico 0 T) (p : M) :
    EqOn (Intrinsic.read (family g h t) p) (g.metric p t) (chartAt Space5 p).target := by
  intro z m
  ext i j
  rw [within g h k,Intrinsic.read_eq]
  have d := entry g k ((chartAt Space5 p).map_target m) i j
  rw [(chartAt Space5 p).right_inv m] at d
  exact d

theorem smooth :
    ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘₅) ((𝓘₅).prod 𝓘(ℝ,Space5 →L[ℝ] Space5 →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (family g h p.1).inner p.2⟩ :
        TotalSpace (Space5 →L[ℝ] Space5 →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘₅ x →L[ℝ] TangentSpace 𝓘₅ x →L[ℝ] ℝ)))
      (Ico 0 T ×ˢ (univ : Set M)) := by
  apply (joint g).congr
  intro u m
  rw [within g h m.1]
  rfl

end Ricci5.TotalMetric
