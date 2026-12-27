import Ricci5.EguchiHansonRealRough
import Ricci5.FibreRoughHomothety

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The full allowance of a constant rescaling of the metric as in the
three convergence assumptions of B2. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

open LocalMetric.ShiftedSlice

theorem scaled_rough_zero {r ν : ℝ} (ha : 0<a) (hr : 0<r) (hn : 0<ν)
    {b : Bool → R → R}
    (s : ∀ i j, ContDiff ℝ 2 (fun x => b i x j)) (o : Overlap b)
    (e : ∀ i x j, roughOne (fun y => r • gram a y) (b i) x j=0)
    (w : ∃ C l : ℝ, ∀ i p, l≤fibreSquare p →
      Bochner.pair (fun y => r • gram a y) (b i) (b i) (coord p) ≤
      C*(1+fibreSquare p)^((-ν)/2)) : ∀ i x, b i x=0 := by
  refine rough_zero ha hn s o ?_ ?_
  · intro i x j
    have h := e i x j
    rw [FibreScale.rough hr (gram_positive ha x)] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hr.ne')
  · obtain ⟨C,l,h⟩ := w
    refine ⟨r*C,l,fun i p hp => ?_⟩
    have z := mul_le_mul_of_nonneg_left (h i p hp) hr.le
    rw [FibreScale.length hr (gram_positive ha _),mul_inv_cancel_left₀ hr.ne'] at z
    rw [mul_assoc]
    exact z

end Ricci5.Kummer.EHMaximum.RealChart
