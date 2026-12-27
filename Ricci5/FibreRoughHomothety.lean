import Ricci5.FibreDualSmooth
import Ricci5.MetricScaling

/-! Constant multiples of limiting metrics are allowed by B2.
Both the rough Laplacian and the squared dual norm gain one inverse
power of the factor used to multiply the metric. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

namespace FibreScale
variable {r : ℝ} {b : CoordinateSpace d → CoordinateSpace d}

theorem inv_mul (hr : 0<r) (h : (g q).PosDef) :
    (r • g q)⁻¹=r⁻¹ • (g q)⁻¹ := by
  letI := invertibleOfNonzero hr.ne'
  simpa only [invOf_eq_inv] using! Matrix.inv_smul (g q) r
    (isUnit_iff_ne_zero.mpr h.det_pos.ne')

theorem grad (hr : 0<r) (g : CoordinateSpace d → CoordinateMatrix d)
    (b : CoordinateSpace d → CoordinateSpace d) :
    gradOne (fun x => r • g x) b=gradOne g b := by
  funext x
  ext i j
  simp only [gradOne,connOne,christoffel_scale g hr.ne']

theorem rough (hr : 0<r) (h : (g q).PosDef) (j : Fin d) :
    roughOne (fun x => r • g x) b q j = r⁻¹*roughOne g b q j := by
  simp only [roughOne,grad hr,nablaTensor,christoffel_scale g hr.ne',
    inv_mul hr h,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem length (hr : 0<r) (h : (g q).PosDef) :
    Bochner.pair (fun x => r • g x) b b q = r⁻¹ * Bochner.pair g b b q := by
  simp only [Bochner.pair,Bochner.contract,inv_mul hr h,Matrix.smul_apply,smul_eq_mul,
    mul_assoc,Finset.mul_sum]

end FibreScale

end Ricci5.LocalMetric.ShiftedSlice
