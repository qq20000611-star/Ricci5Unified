import Ricci5.ChartCalculus
import Ricci5.AdaptedGeometry
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-! The coordinate transition hypotheses are consequences of the smooth
atlas and the existing metric overlap field of a Ricci flow. -/

noncomputable section
open Set Matrix Filter Topology
open scoped ContDiff Manifold
namespace Ricci5
open LocalMetric
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X] [IsManifold 𝓘(ℝ, Space5) ∞ X]

theorem chartChange_smooth (p q : X) :
    ContDiffOn ℝ 3 (chartChange p q) ((chartAt Space5 p).symm ≫ₕ (chartAt Space5 q)).source := by
  have hc := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Space5)) (n := ∞) q p
  rw [ext_coord_change_source] at hc
  have hs := hc.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  change ContDiffOn ℝ 3 (fun x => (chartAt Space5 q) ((chartAt Space5 p).symm x)) _
  simpa [extChartAt_coe, extChartAt_coe_symm, Function.comp_def] using hs

theorem ChartRicciFlow.metricChange {T : ℝ} (g : ChartRicciFlow X T) {t : ℝ} (ht : t ∈ Ico 0 T)
    (p q : X) {y : X} (hp : y ∈ (chartAt Space5 p).source) (hq : y ∈ (chartAt Space5 q).source) :
    MetricChangeAt (g.metric p t) (g.metric q t) (chartChange p q) (chartAt Space5 p y) := by
  let P := chartAt Space5 p
  let Q := chartAt Space5 q
  let S := (P.symm ≫ₕ Q).source
  have hy : P y ∈ S := by
    change P y ∈ P.target ∧ P.symm (P y) ∈ Q.source
    exact ⟨P.map_source hp, (P.left_inv hp).symm ▸ hq⟩
  have hn := (P.symm ≫ₕ Q).open_source.mem_nhds hy
  have he : chartChange p q (P y) = Q y := congrArg Q (P.left_inv hp)
  refine ⟨g.regular_spatial_chart p ht (P.map_source hp), ?_, (chartChange_smooth p q).contDiffAt hn, ?_⟩
  · rw [he]
    exact g.regular_spatial_chart q ht (Q.map_source hq)
  · filter_upwards [hn] with z hz
    have hz' : z ∈ P.target ∧ P.symm z ∈ Q.source := hz
    have huv := g.overlap p q t ht (P.symm z) (P.map_target hz'.1) hz'.2
    change ∀ i j, g.metric p t (P (P.symm z)) i j =
      ∑ a, ∑ b, jac (chartChange p q) (P (P.symm z)) a i * g.metric q t (Q (P.symm z)) a b *
        jac (chartChange p q) (P (P.symm z)) b j at huv
    rw [P.right_inv hz'.1] at huv
    ext i j
    rw [huv i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm

end Ricci5
