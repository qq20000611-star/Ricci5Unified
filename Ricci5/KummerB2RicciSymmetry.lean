import Ricci5.KummerB2Axis

/-! # Symmetry of the five-dimensional Ricci tensor and defect -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Axis
open OrthogonalSlice (lieMetric)
variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : Param 2 → Param m} {u : Param 2} {q : X}

local notation "Γ" => christoffel

section
variable {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x)
include h

theorem cyclic (l k i j) : riemann g x l k i j + riemann g x l i j k +
    riemann g x l j k i = 0 := by
  have d a b c : D (fun y => Γ g y l a b) c x = D (fun y => Γ g y l b a) c x :=
    partial_germ_eq (h.near.mono fun _ v => fibre_symbol_symm v _ _ _) _
  unfold riemann
  rw [d j k,d i k,d i j]
  simp only [fibre_symbol_symm h _ j k,fibre_symbol_symm h _ i k,fibre_symbol_symm h _ i j,
    Finset.sum_sub_distrib]
  ring

theorem curvature_trace (i j) : (∑ l, riemann g x l l i j) = 0 := by
  have d l : ∑ k, (g x)⁻¹ l k * lowered g x k l i j = riemann g x l l i j := by
    change ((g x)⁻¹ *ᵥ (g x *ᵥ fun a => riemann g x a l i j)) l = _
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ h.at_point.det_pos.ne'.isUnit,one_mulVec]
  have e : ∑ l, ∑ k, (g x)⁻¹ l k * lowered g x k l i j =
      -∑ l, ∑ k, (g x)⁻¹ l k * lowered g x k l i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [real_metric_symm h.at_point.inv k l,lowered_skew_first h l k,mul_neg]
  simp only [d] at e
  linarith

theorem ricci_symm (i j) : ricci g x i j = ricci g x j i := by
  have e k : riemann g x k i k j + riemann g x k k j i = riemann g x k j k i := by
    have s : riemann g x k j i k = -riemann g x k j k i := by
      simp only [riemann,Finset.sum_sub_distrib]
      ring
    have u := cyclic h k i k j
    rw [s] at u
    exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  have a := Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _ => e k)
  rw [Finset.sum_add_distrib,curvature_trace h,add_zero] at a
  exact a

theorem lie_symm (χ : Space5 → Space5) (i j) : lieMetric g χ x i j = lieMetric g χ x j i := by
  apply Finset.sum_congr rfl
  intro l _
  have e : (fun y => g y i j) =ᶠ[𝓝 x] fun y => g y j i :=
    h.positive.mono fun _ b => real_metric_symm b i j
  rw [partial_germ_eq e,real_metric_symm h.at_point l j,real_metric_symm h.at_point i l]
  ring
end

theorem E_symm (h : FamilyRegular M V P u q) (i j) : E M V P u q i j = E M V P u q j i := by
  have t : ∀ᶠ z in 𝓝 (u 1), (axialMetric M V P z (insertSlice (u 0) q)).PosDef := by
    have d := h.block_near
    rw [← spatial_insert u q] at d
    exact ((time_smooth (insertSlice (u 0) q)).continuous.continuousAt.eventually d).mono
      fun _ f => f.1
  have e : (fun z => axialMetric M V P z (insertSlice (u 0) q) i j) =ᶠ[𝓝 (u 1)]
      fun z => axialMetric M V P z (insertSlice (u 0) q) j i :=
    t.mono fun _ a => real_metric_symm a i j
  unfold E defect gaugedTime physicalRate
  rw [e.deriv_eq,ricci_symm h.ambient.1 i j,lie_symm h.ambient.1 _ i j]

end Axis
end Ricci5.Kummer.AxialGauge
