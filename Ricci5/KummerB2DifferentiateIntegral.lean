import Ricci5.KummerB2Integration

/-! # Higher derivatives of the integral with respect to a fixed measure -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}

open MeasureTheory
variable {Y : Type*} [MeasurableSpace Y] {μ : Ω → Measure Y}
  {U : Region Ω m} {f : Quantity Ω m Y}

variable [∀ w, IsFiniteMeasure (μ w)]

namespace Measured

theorem smooth_total (b : Measured U μ f) (a : Full U f) (w p) (hp : p ∈ U.dom w) :
    ContDiffAt ℝ ∞ (total μ f w) p := by
  apply ContDiffOn.contDiffAt _ ((U.opens _).mem_nhds hp)
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun q hq => (b.has a w q hq).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (U.opens w)]
    refine ⟨fun q hq => (b.has a w q hq).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply (U.opens w).contDiffOn_iff.mpr
    intro q hq
    have e := lin_contDiff (u:=fun i => total μ (qd f i) w)
      fun i => (ih (b.derivative a i) (a.derivative i)).contDiffAt ((U.opens w).mem_nhds hq)
    exact e.congr_of_eventuallyEq (eventually_of_mem ((U.opens w).mem_nhds hq)
      fun z hz => (b.has a w z hz).fderiv)

theorem diff_total (b : Measured U μ f) (a : Full U f) (w p) (hp : p ∈ U.dom w) (l) :
    diff l (total μ f w) p = total μ (qp f l) w p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    have e : diff l (total μ f w) =ᶠ[𝓝 p] total μ (qp f l) w :=
      eventually_of_mem ((U.opens w).mem_nhds hp) ih
    rw [diff_cons,partial_germ_eq e,partialDeriv,((b.parameters a l).has
      (a.parameters l) w p hp).fderiv,lin_unit]
    rfl

theorem full_total (b : Measured U μ f) (a : Full U f)
    {C : ℝ} (c : 0 ≤ C) (bd : ∀ w p, p ∈ U.dom w → (μ w).real univ ≤ C) :
    Full U (fun w p (_ : ι) => total μ f w p) := by
  apply Full.of_bounds (fun w p hp _ => b.smooth_total a w p hp)
  intro l
  obtain ⟨B,d,k⟩ := (a.parameters l).val
  refine ⟨B*C,mul_nonneg d c,?_⟩
  intro w p hp j
  change |diff l (total μ f w) p| ≤ _
  rw [b.diff_total a w p hp,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=B) (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]; exact k w p hp y)).trans (mul_le_mul_of_nonneg_left (bd w p hp) d)

end Measured
end Ricci5.Kummer.AxialGauge
