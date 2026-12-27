import Ricci5.KummerBoxAlgebra
import Ricci5.KummerSmallFrechetBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Composition with a scalar function of the tip parameters preserves
the spatial Hölder box. Taking spatial differences before applying the
chain estimate keeps the full exponent and the original spatial scale. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

theorem multi_box_compose {S : Set E} {t α : ℝ} {F : ℝ → E → ℝ}
    {φ : (Tip → ℝ) → ℝ} {u : Tip → ℝ} {D M : ℕ → ℝ}
    (ht : 0 < t)
    (sm : ∀ x ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) (fun b => F b x) (φ u))
    (bd : ∀ n, Box S t α (fun x => iteratedDeriv n (fun b => F b x) (φ u)) (M n))
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ u) (bφ : ∀ n, ‖iteratedFDeriv ℝ n φ u‖ ≤ D n)
    (n : ℕ) (d : Fin n → (Tip → ℝ)) (hd : ∀ k, ‖d k‖ ≤ 1) :
    Box S t α (fun x => iteratedFDeriv ℝ n (fun v => F (φ v) x) u d)
      (frechetCompCost D M n) := by
  have eval (L : (Tip → ℝ) [×n]→L[ℝ] ℝ) : |L d| ≤ ‖L‖ := by
    simpa only [Real.norm_eq_abs,Finset.prod_const_one,mul_one] using
      L.le_opNorm_mul_prod_of_le (b:=fun _ => 1) hd
  refine ⟨(frechetCompCost_pos D M n).le,?_,?_⟩
  · intro x hx
    have outer (k : ℕ) : ‖iteratedFDeriv ℝ k (fun b => F b x) (φ u)‖ ≤ M k := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (bd k).sup x hx
    exact (eval _).trans (frechet_comp_bound hφ (sm x hx) bφ outer n)
  · intro x hx z hz
    have pos := Real.rpow_pos_of_pos ht α
    let ε := ‖x-z‖^α / t^α
    have he : 0 ≤ ε := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) pos.le
    have diff (k : ℕ) :
        ‖iteratedFDeriv ℝ k (fun b => F b x - F b z) (φ u)‖ ≤ M k * ε := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_fun_sub ((sm x hx).of_le (by simp)) ((sm z hz).of_le (by simp)),
        Real.norm_eq_abs]
      unfold ε
      rw [← mul_div_assoc,le_div_iff₀ pos,mul_comm _ (t^α)]
      exact (bd k).osc x hx z hz
    have est := small_comp_bound hφ ((sm x hx).sub (sm z hz)) he bφ diff n
    have fx : ContDiffAt ℝ n (fun v => F (φ v) x) u := ((sm x hx).comp u hφ).of_le (by simp)
    have fz : ContDiffAt ℝ n (fun v => F (φ v) z) u := ((sm z hz).comp u hφ).of_le (by simp)
    have e := (eval _).trans est
    change |iteratedFDeriv ℝ n ((fun v => F (φ v) x) - (fun v => F (φ v) z)) u d| ≤ _ at e
    rw [iteratedFDeriv_sub_apply fx fz] at e
    unfold ε at e
    rw [← mul_div_assoc,le_div_iff₀ pos,mul_comm _ (t^α)] at e
    exact e

end Ricci5.Kummer.RealGeometry
