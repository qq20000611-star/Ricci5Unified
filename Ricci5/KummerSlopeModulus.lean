import Ricci5.KummerSlopeMean
import Ricci5.KummerSlopeInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A Lipschitz modulus for the parameter derivative in time and in
space yields a Hölder modulus for the difference quotient error.
No mixed derivative of the difference quotient is needed. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry

def slopeModulus (K α r : ℝ) := K*r + 2*K*r^(1-α)

theorem slopeModulus_nonneg {K r : ℝ} (α : ℝ) (hk : 0 ≤ K) (hr : 0 ≤ r) :
    0 ≤ slopeModulus K α r := by unfold slopeModulus; positivity

theorem slopeModulus_tendsto {α : ℝ} (hb : α < 1) (K t : ℝ) :
    Tendsto (fun a => slopeModulus K α (dist a t)) (𝓝[≠] t) (𝓝 0) := by
  have h : Tendsto (fun a => dist a t) (𝓝[≠] t) (𝓝 0) := by
    have reg : Continuous (fun x => dist x t) := continuous_id.dist continuous_const
    simpa using (reg.tendsto t).mono_left (nhdsWithin_le_nhds (s:={t}ᶜ))
  have pos := sub_pos.mpr hb
  have pow := h.rpow_const (p:=1-α) (Or.inr pos.le)
  simpa only [slopeModulus,Real.zero_rpow pos.ne',mul_zero,zero_add] using
    (h.const_mul K).add (pow.const_mul (2*K))

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoMetricSpace X]
    {a t K α : ℝ} {f g : ℝ → X → F} {S : Set X}

theorem slope_modulus_bound (hne : a ≠ t) (hk : 0 ≤ K) (ha : 0 < α) (hb : α < 1)
    (der : ∀ b ∈ closedBall t (dist a t), ∀ x ∈ S,
      HasDerivAt (fun r => f r x) (g b x) b)
    (time : ∀ b ∈ closedBall t (dist a t), ∀ x ∈ S, ‖g b x - g t x‖ ≤ K * dist b t)
    (space : ∀ b ∈ closedBall t (dist a t), ∀ x ∈ S, ∀ z ∈ S,
      ‖g b x - g b z‖ ≤ K * dist x z) :
    let e := fun x => (a-t)⁻¹ • (f a x - f t x) - g t x
    let q := slopeModulus K α (dist a t)
    (∀ x ∈ S, ‖e x‖ ≤ q) ∧ ∀ x ∈ S, ∀ z ∈ S, ‖e x - e z‖ ≤ q * dist x z ^ α := by
  have uniform (b) (h : b ∈ closedBall t (dist a t)) (x) (hx : x ∈ S) :
      ‖g b x - g t x‖ ≤ K * dist a t :=
    (time b h x hx).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp h) hk)
  dsimp only
  constructor
  · intro x hx
    exact (slope_error_le (f:=fun b => f b x) (g:=fun b => g b x) hne
      (fun b h => der b h x hx) (fun b h => uniform b h x hx)).trans
      (le_add_of_nonneg_right (by positivity))
  intro x hx z hz
  let D := 2*K*dist a t^(1-α)
  have est (b) (h : b ∈ closedBall t (dist a t)) :
      ‖(g b x - g b z) - (g t x - g t z)‖ ≤ D * dist x z ^ α := by
    apply slope_interpolation dist_nonneg dist_nonneg (norm_nonneg _) (by positivity) ha hb
    · rw [sub_sub_sub_comm,two_mul,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (uniform b h x hx) (uniform b h z hz))
    · rw [two_mul,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (space b h x hx z hz)
        (space t (mem_closedBall_self dist_nonneg) x hx z hz))
  have diff := slope_error_le (f:=fun b => f b x - f b z) (g:=fun b => g b x - g b z)
    hne (fun b h => (der b h x hx).sub (der b h z hz)) est
  rw [sub_sub_sub_comm (f a x) (f a z),smul_sub,sub_sub_sub_comm] at diff
  exact diff.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg hk dist_nonneg)) (by positivity))

end Ricci5.Kummer.RealGeometry
