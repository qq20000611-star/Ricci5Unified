import Ricci5.FibreRoughDilation

/-! Exact scale invariance of the two physical lengths in the pointwise
part of the weighted rough Laplace estimate, in the metric dual norm. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

namespace Dilation
def dualLength (m : CoordinateMatrix d) (b : CoordinateSpace d) :=
  Real.sqrt (b ⬝ᵥ (m⁻¹ *ᵥ b))

theorem dualLength_mul (m : CoordinateMatrix d) (b : CoordinateSpace d) {c : ℝ} (hc : 0≤c) :
    dualLength m (fun i => c*b i) = c * dualLength m b := by
  have e : (fun i => c*b i)=c • b := rfl
  rw [dualLength,e,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc,dualLength]

theorem scaled_weight (m : CoordinateMatrix d) (b : CoordinateSpace d) {r s : ℝ}
    (hr : 0<r) (hs : 0<s) (ν : ℝ) :
    (s/r)^ν * dualLength m (fun j => r^ν*b j) = s^ν * dualLength m b := by
  rw [dualLength_mul m b (Real.rpow_pos_of_pos hr ν).le,Real.div_rpow hs.le hr.le,
    ← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr ν).ne']

theorem invariant (p : CoordinateSpace d) {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (m : CoordinateSpace d → CoordinateMatrix d) (b : CoordinateSpace d → CoordinateSpace d)
    (ν : ℝ) (x : CoordinateSpace d) :
    (s/r)^ν * dualLength (metric p r m x) (form p r b (r^ν) x) =
      s^ν * dualLength (m (coord p r x)) (b (coord p r x)) ∧
    (s/r)^(ν+2) * dualLength (metric p r m x)
        (roughOne (metric p r m) (form p r b (r^ν)) x) =
      s^(ν+2) * dualLength (m (coord p r x)) (roughOne m b (coord p r x)) := by
  constructor
  · exact scaled_weight _ _ hr hs ν
  · have e : roughOne (metric p r m) (form p r b (r^ν)) x =
        fun j => r^(ν+2)*roughOne m b (coord p r x) j :=
      funext fun j => (normalized p m b hr ν x j).2
    rw [e]
    exact scaled_weight _ _ hr hs (ν+2)

end Dilation

end Ricci5.LocalMetric.ShiftedSlice
