import Ricci5.KummerB2NewDensity
import Ricci5.KummerB2Geometry

/-! # The volume variation integrates to zero -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

open MeasureTheory
variable {Y : Type*} [MeasurableSpace Y] {ρ : Radii a M.s}
namespace Volumes
variable (P : M.Volumes U ρ Y)

theorem integral_zero (h : M.SmoothMetric U) {V₀ : ℝ} (b : Scalar U a c)
    (same : ∀ w p, p ∈ U.dom w → (∫ y, P.J c w p y ∂P.μ w) = V₀)
    (w p) (hp : p ∈ U.dom w) (l) :
    (∫ y, qd (P.J c) l w p y ∂P.μ w) = 0 := by
  let _ := P.finite
  have t : total P.μ (P.J c) w =ᶠ[𝓝 p] fun _ => V₀ :=
    eventually_of_mem ((U.opens w).mem_nhds hp) (same w)
  have hq : D (total P.μ (P.J c) w) l p = ∫ y, qd (P.J c) l w p y ∂P.μ w :=
    (P.measured_J c).diff_total (P.full_J h b) w p hp [l]
  rw [← hq,partial_germ_eq t]
  simp
end Volumes

namespace Geometry
variable [TopologicalSpace Y] {P : M.Volumes U ρ Y} (Q : Geometry P)

theorem new_volume (c : Ω → Param m → ℝ) (w p) (hp : p ∈ U.dom w) :
    (Q.cover w).Volume (fun i => M.fibre c w i p) (P.μ w) (P.J c w p) := by
  intro i f hf e
  have a x : Local.density (M.fibre c w i p) x = c w p ^ 2 * Local.density (M.raw w p i) x := by
    have s : M.fibre c w i p x = c w p • M.raw w p i x := smul_comm _ _ _
    rw [Local.density,s,Matrix.det_smul,Fintype.card_fin,
      show c w p ^ 4 = (c w p ^ 2)^2 by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
    rfl
  simp only [P.J_eq,a,mul_left_comm _ (c w p ^ 2)]
  rw [integral_const_mul,integral_const_mul,Q.volume _ _ hp i f hf e]

end Geometry
end Marking
end Ricci5.Kummer.AxialGauge
