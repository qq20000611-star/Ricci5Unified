import Ricci5.KummerLocalHolderFamily
import Ricci5.KummerPatchSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover all four normalized components, near any interior point of
a physical test cube, using the value and two-point inequalities alone. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

namespace Localize

theorem test_holder {P : BackgroundScale} {u : OneForm} {ν α F h : ℝ} {x : E} {c : LocalPatch}
    (src : SourceCharts P ν α u F) (hh : 0 < h) (h1 : h ≤ 1)
    (ad : Admissible P h c) (hx : x ∈ ball (0:E) h) :
    UniformHolderNear α (fun _ => patchForm P c (-(ν+2)) u) x := by
  let w := rowWeight (-(ν+1)) h c
  let A := max 0 (F/w)
  let B := max 0 (F/(w*h^α))
  refine ⟨closedBall (0:E) h,mem_of_superset (isOpen_ball.mem_nhds hx)
    ball_subset_closedBall,A,B,le_max_left _ _,?_,?_⟩
  · intro n z hz
    apply (pi_norm_le_iff_of_nonneg (le_max_left _ _)).mpr
    intro j
    exact ((src c h hh h1 ad j).1 z hz).trans (le_max_right _ _)
  · intro n z hz y hy
    rw [dist_eq_norm,dist_eq_norm]
    have nn : 0 ≤ B := le_max_left _ _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg nn (Real.rpow_nonneg (norm_nonneg _) α))).mpr
    intro j
    exact ((src c h hh h1 ad j).2 z hz y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) α))

end Localize
end Ricci5.Kummer.RealGeometry
