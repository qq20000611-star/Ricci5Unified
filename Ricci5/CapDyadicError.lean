import Ricci5.CapGeometricDefect

/-! Dimensionless budget for the projections in Appendix A3. The
geometric defect is summed on all shells, even when convergence on
each fixed shell has no uniform rate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Topology
namespace Ricci5.CapMoments

structure DyadicError where
  σ : ℝ
  C : ℝ
  a : ℕ → ℝ
  slow : ℕ → ℝ
  cutoff : ℕ → ℝ
  d : ℕ → ℕ → ℝ
  exponent : 0<σ
  positive : ∀ n, 0<a n
  slow_nn : ∀ n, 0≤slow n
  cutoff_nn : ∀ n, 0≤cutoff n
  freeze : Tendsto slow atTop (𝓝 0)
  separate : Tendsto cutoff atTop (𝓝 0)
  annular : ∀ n j, 0≤d n j ∧ d n j≤C/(a n*2^j)^6
  local_small : ∀ j, Tendsto (fun n => a n^6*d n j) atTop (𝓝 0)

namespace DyadicError
variable (e : DyadicError)
def weight (n j : ℕ) := normalizedDefect e.σ (e.a n) j (e.d n j)
def geometric (n : ℕ) := ∑' j, e.weight n j
def edge (n : ℕ) := e.cutoff n^(e.σ+2)
def error (n : ℕ) := e.slow n+e.edge n+e.geometric n

theorem weight_nn (n j : ℕ) : 0≤e.weight n j := by
  rw [weight,defect_rescaling (e.positive n)]
  have hr := ratio_pos e.σ
  have ha := e.positive n
  have hd := (e.annular n j).1
  positivity

theorem sum (n : ℕ) : HasSum (e.weight n) (e.geometric n) := by
  have hr := ratio_pos e.σ
  have hlt : ratio e.σ/4 < 1 := by linarith [ratio_lt_one e.exponent]
  have hsum := (summable_geometric_of_lt_one (by positivity : 0 ≤ ratio e.σ/4) hlt).mul_left e.C
  exact (Summable.of_norm_bounded hsum fun j => defect_domination (e.positive n) e.σ j
    (e.annular n j).1 (e.annular n j).2).hasSum

theorem geometric_nn (n : ℕ) : 0≤e.geometric n := tsum_nonneg (e.weight_nn n)
theorem edge_nn (n : ℕ) : 0≤e.edge n := Real.rpow_nonneg (e.cutoff_nn n) _
theorem error_nn (n : ℕ) : 0≤e.error n := add_nonneg (add_nonneg (e.slow_nn n) (e.edge_nn n)) (e.geometric_nn n)

theorem small : Tendsto e.error atTop (𝓝 0) := by
  have hs : Tendsto e.geometric atTop (𝓝 0) :=
    defect_tendsto_zero e.positive e.exponent e.d e.annular e.local_small
  have hp : 0<e.σ+2 := by linarith [e.exponent]
  have hc : Tendsto e.edge atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using!
      (e.separate.rpow_const (p:=e.σ+2) (Or.inr hp.le))
  simpa only [zero_add] using! (e.freeze.add hc).add hs

end DyadicError
end Ricci5.CapMoments
