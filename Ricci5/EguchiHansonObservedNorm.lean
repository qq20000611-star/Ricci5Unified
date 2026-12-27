import Ricci5.EguchiHansonAncientBlocks
import Ricci5.Coordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Continuity of the prelimit five-dimensional metric norm at a
rescaled core observation. Only coefficient convergence is needed. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

namespace AncientBlocks.Mark
variable {h1 : (0:ℝ)<1} {z : ℝ} {b : AncientBlocks h1 c z}

theorem matrix_zero (m : Mark b) (hc : 0<c) : m.matrix=0 := by
  have k := m.square_zero hc
  unfold matrixSquare at k
  funext i j
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (m.matrix i j))).mp k i (Finset.mem_univ _)
  have x := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (m.matrix i j))).mp e j (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp x

set_option maxRecDepth 4096 in
theorem norm_limit (m : Mark b) (hc : 0<c)
    {G A : ℕ → MetricMatrix} {g : MetricMatrix} (hg : g.det≠0)
    (gLim : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (g i j)))
    (aLim : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (m.matrix i j))) :
    Tendsto (fun n => covariantNorm 2 (G n) (fun I => A n (I 0) (I 1))) atTop
      (𝓝 (Real.sqrt (matrixSquare m.matrix))) := by
  have g' : Tendsto G atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (gLim i)
  have ri : ContinuousAt (Ring.inverse : ℝ → ℝ) g.det := by
    have eq : (Ring.inverse : ℝ → ℝ)=Inv.inv := funext fun _ => Ring.inverse_eq_inv _
    rw [eq]
    exact continuousAt_inv₀ hg
  have inv : Tendsto (fun n => (G n)⁻¹) atTop (𝓝 g⁻¹) :=
    (continuousAt_matrix_inv g ri).tendsto.comp g'
  have entry (i j) : Tendsto (fun n => (G n)⁻¹ i j) atTop (𝓝 (g⁻¹ i j)) :=
    (continuous_id.matrix_elem i j).continuousAt.tendsto.comp inv
  have lim : Tendsto (fun n => covariantNorm 2 (G n) (fun I => A n (I 0) (I 1))) atTop
      (𝓝 (covariantNorm 2 g (fun I => m.matrix (I 0) (I 1)))) := by
    unfold covariantNorm
    apply Real.continuous_sqrt.continuousAt.tendsto.comp
    apply tendsto_finset_sum
    intro I _
    apply tendsto_finset_sum
    intro K _
    exact ((tendsto_finset_prod Finset.univ (fun k _ => entry (I k) (K k))).mul
      (aLim (I 0) (I 1))).mul (aLim (K 0) (K 1))
  rw [m.square_zero hc]
  rw [m.matrix_zero hc] at lim
  simpa only [covariantNorm,Matrix.zero_apply,mul_zero,Finset.sum_const_zero] using lim

theorem from_entries (m : Mark b) (hc : 0<c)
    {G A : ℕ → MetricMatrix} {g : MetricMatrix} (hg : g.det≠0)
    (gLim : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (g i j)))
    (aLim : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (m.matrix i j)))
    {d : ℕ → ℝ} {r : ℝ} (ratio : Tendsto d atTop (𝓝 r)) :
    Observation (fun n => d n*covariantNorm 2 (G n) (fun I => A n (I 0) (I 1))) :=
  m.observation hc (ratio.mul (m.norm_limit hc hg gLim aLim))

end AncientBlocks.Mark

end Ricci5.EguchiHanson.Link
