import Ricci5.KummerSchauderKernel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-! A continuous positive metric on a compact parameter set has a
uniform entrywise inverse bound. Continuity is only needed within the
set, so the conclusion also applies to closed chart pieces. -/
open Set Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder

theorem compact_inverse {X : Type} [TopologicalSpace X] {S : Set X}
    {m : X → Matrix I I ℝ} (hc : IsCompact S) (hp : ∀ x ∈ S, (m x).PosDef)
    (cont : ∀ i j, ContinuousOn (fun x => m x i j) S) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ S, ∀ i j, |(m x)⁻¹ i j| ≤ K := by
  let D : X → I → I → ℝ := fun x i j => (m x)⁻¹ i j
  have cd : ContinuousOn D S := by
    intro x hx
    have cm : Tendsto m (𝓝[S] x) (𝓝 (m x)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => cont i j x hx
    have ci : ContinuousAt (Ring.inverse : ℝ → ℝ) (m x).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
      exact continuousAt_inv₀ (hp x hx).det_pos.ne'
    exact (continuousAt_matrix_inv _ ci).tendsto.comp cm
  obtain ⟨A,bound⟩ := hc.exists_bound_of_continuousOn cd
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx i j
  exact (norm_le_pi_norm (D x i) j).trans ((norm_le_pi_norm (D x) i).trans
    ((bound x hx).trans (le_max_right _ _)))

end Ricci5.Kummer.RealGeometry

