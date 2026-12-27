import Ricci5.KummerVariableInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Hölder estimates on subboxes. The scale is part of the statement,
so the rules for the lower order coefficients do not lose powers of t. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv

structure Box (S : Set E) (t α : ℝ) (f : E → ℝ) (M : ℝ) : Prop where
  nonneg : 0≤M
  sup : ∀ x ∈ S, |f x|≤M
  osc : ∀ x ∈ S, ∀ y ∈ S, t^α*|f x-f y| ≤ M*‖x-y‖^α

namespace Box
variable {S S' : Set E} {t r α M N : ℝ} {f g : E → ℝ}

theorem mono (h : Box S t α f M) (le : M≤N) : Box S t α f N :=
  ⟨h.nonneg.trans le,fun x hx => (h.sup x hx).trans le,fun x hx y hy =>
    (h.osc x hx y hy).trans (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem restrict (h : Box S t α f M) (sub : S' ⊆ S) (hr : 0≤r) (le : r≤t)
    (ha : 0≤α) : Box S' r α f M :=
  ⟨h.nonneg,fun x hx => h.sup x (sub hx),fun x hx y hy =>
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr le ha) (abs_nonneg _)).trans
      (h.osc x (sub hx) y (sub hy))⟩

theorem add (h : Box S t α f M) (k : Box S t α g N) (ht : 0≤t) :
    Box S t α (fun x => f x + g x) (M+N) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,
    fun x hx => (abs_add_le _ _).trans (add_le_add (h.sup x hx) (k.sup x hx)),?_⟩
  intro x hx y hy
  rw [show f x + g x - (f y + g y) = f x - f y + (g x - g y) by ring,add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg ht α)).trans ?_
  rw [mul_add]
  exact add_le_add (h.osc x hx y hy) (k.osc x hx y hy)

theorem sub (h : Box S t α f M) (k : Box S t α g N) (ht : 0≤t) :
    Box S t α (fun x => f x - g x) (M+N) := by
  have neg : Box S t α (fun x => -g x) N := by
    refine ⟨k.nonneg,fun x hx => by rw [abs_neg]; exact k.sup x hx,?_⟩
    intro x hx y hy
    rw [show -g x - -g y = -(g x - g y) by ring,abs_neg]
    exact k.osc x hx y hy
  exact h.add neg ht

theorem mul (h : Box S t α f M) (k : Box S t α g N) (ht : 0≤t) :
    Box S t α (fun x => f x * g x) (2*M*N) := by
  have hn := h.nonneg
  have kn := k.nonneg
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact (mul_le_mul (h.sup x hx) (k.sup x hx) (abs_nonneg _) hn).trans
      (by linarith [mul_nonneg hn kn])
  · intro x hx y hy
    have ht' := Real.rpow_nonneg ht α
    rw [show f x * g x - f y * g y =
      f x*(g x-g y)+(f x-f y)*g y by ring]
    have a := mul_le_mul (h.sup x hx) (k.osc x hx y hy) (mul_nonneg ht' (abs_nonneg _)) hn
    have b := mul_le_mul (k.sup y hy) (h.osc x hx y hy) (mul_nonneg ht' (abs_nonneg _)) kn
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht').trans ?_
    rw [abs_mul,abs_mul]
    linarith

theorem sum {v : I → E → ℝ} (h : ∀ i, Box S t α (v i) M) (ht : 0≤t) :
    Box S t α (fun x => ∑ i, v i x) (4*M) := by
  refine ⟨mul_nonneg (by norm_num) (h 0).nonneg,?_,?_⟩
  · intro x hx
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => (h i).sup x hx)).trans_eq (by simp))
  · intro x hx y hy
    rw [mul_assoc]
    exact four_sum_osc (Real.rpow_nonneg ht α) (fun i => (h i).osc x hx y hy)

end Box

end SecondOrder
end Ricci5.Kummer.Schauder
