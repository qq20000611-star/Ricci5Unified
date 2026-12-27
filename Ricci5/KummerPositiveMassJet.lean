import Ricci5.KummerMassUniform
import Mathlib.Analysis.Calculus.ContDiff.Bounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Positive-order derivatives remove an additive constant and retain
the full fourth-power factor of the linear mass functional. -/
open Filter Topology
namespace Ricci5.Kummer.RealGeometry

theorem positive_mass_jet {f : (Tip → ℝ) → ℝ} {g : (Tip → ℝ) → Tip → ℝ}
    {L : (Tip → ℝ) →L[ℝ] ℝ} {c K a : ℝ} {D : ℕ → ℝ} {u : Tip → ℝ}
    (hK : 0 ≤ K) (hL : ‖L‖ ≤ K*a^4) (hg : MassJetBound g u D)
    (eq : f =ᶠ[𝓝 u] fun v => c + L (g v)) (n : ℕ) (hn : 0 < n) :
    ‖iteratedFDeriv ℝ n f u‖ ≤ (K * D n) * a^4 := by
  have sm : ContDiffAt ℝ n (L ∘ g) u :=
    (L.contDiff.contDiffAt.comp u hg.1).of_le (by simp)
  rw [(eq.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds]
  change ‖iteratedFDeriv ℝ n ((fun _ : Tip → ℝ => c) + (L ∘ g)) u‖ ≤ _
  rw [iteratedFDeriv_add_apply contDiffAt_const sm,
    iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, zero_add]
  refine (L.norm_iteratedFDeriv_comp_left hg.1 (by simp)).trans ?_
  rw [mul_right_comm K (D n)]
  exact mul_le_mul hL (hg.2 n) (norm_nonneg _) (mul_nonneg hK (by positivity))

end Ricci5.Kummer.RealGeometry
