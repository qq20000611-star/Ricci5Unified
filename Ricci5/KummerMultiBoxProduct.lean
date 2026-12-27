import Ricci5.KummerSmallFrechetBounds
import Ricci5.KummerMultiBoxNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A full parameter Leibniz estimate for the product in a spatial
Hölder box. Each of the two oscillation terms carries the common
scale factor of the second field. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

private theorem cost_scale_left (M B : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    frechetSmulCost (fun k => M k * r) B n = frechetSmulCost M B n * r := by
  rw [frechetSmulCost,frechetSmulCost,scalarProductCost,scalarProductCost,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem product_osc {f g p q : (Tip → ℝ) → ℝ} {M B : ℕ → ℝ}
    {u : Tip → ℝ} {r ε : ℝ} (hr : 0 ≤ r) (he : 0 ≤ ε)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f u) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g u)
    (hp : ContDiffAt ℝ (⊤ : ℕ∞) p u) (hq : ContDiffAt ℝ (⊤ : ℕ∞) q u)
    (bf : ∀ k, ‖iteratedFDeriv ℝ k f u‖ ≤ M k)
    (bq : ∀ k, ‖iteratedFDeriv ℝ k q u‖ ≤ B k * ε)
    (df : ∀ k, ‖iteratedFDeriv ℝ k (f-p) u‖ ≤ M k * r)
    (dg : ∀ k, ‖iteratedFDeriv ℝ k (g-q) u‖ ≤ B k * ε * r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f*g) u - iteratedFDeriv ℝ n (p*q) u‖ ≤
      2 * frechetSmulCost M B n * ε * r := by
  have a : ‖iteratedFDeriv ℝ n (f*(g-q)) u‖ ≤ frechetSmulCost M B n * (ε*r) := by
    exact small_smul_bound hf (hg.sub hq) (mul_nonneg he hr) bf
      (fun k => by rw [← mul_assoc]; exact dg k) n
  have b : ‖iteratedFDeriv ℝ n ((f-p)*q) u‖ ≤
      frechetSmulCost (fun k => M k * r) B n * ε :=
    small_smul_bound (hf.sub hp) hq he df bq n
  rw [cost_scale_left] at b
  have id : f*g - p*q = f*(g-q) + (f-p)*q := by ring
  have hn : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by simp
  rw [← iteratedFDeriv_sub_apply (f:=f*g) (g:=p*q) ((hf.mul hg).of_le hn) ((hp.mul hq).of_le hn),id,
    iteratedFDeriv_add_apply (f:=f*(g-q)) (g:=(f-p)*q) ((hf.mul (hg.sub hq)).of_le hn) (((hf.sub hp).mul hq).of_le hn)]
  exact (norm_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem multi_box_product {f g : (Tip → ℝ) → E → ℝ} {S : Set E} {t α ε : ℝ}
    {u : Tip → ℝ} {M B : ℕ → ℝ}
    (ht : 0 < t) (he : 0 ≤ ε)
    (hf : ∀ x ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => f v x) u)
    (hg : ∀ x ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => g v x) u)
    (bf : ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) →
      Box S t α (fun x => iteratedFDeriv ℝ n (fun v => f v x) u d) (M n))
    (bg : ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) →
      Box S t α (fun x => iteratedFDeriv ℝ n (fun v => g v x) u d) (B n * ε))
    (n : ℕ) (d : Fin n → (Tip → ℝ)) (unit : ∀ k, ‖d k‖ ≤ 1) :
    Box S t α (fun x => iteratedFDeriv ℝ n (fun v => f v x * g v x) u d)
      (2 * frechetSmulCost M B n * ε) := by
  have F := multi_box_norm ht hf bf
  have G := multi_box_norm (M:=fun i => B i * ε) ht hg bg
  have hd : ‖d‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr unit
  have m0 (k : ℕ) : 0 ≤ M k := (bf k (fun _ => 0) (by simp)).nonneg
  have b0 (k : ℕ) : 0 ≤ B k * ε := (bg k (fun _ => 0) (by simp)).nonneg
  have pos : 0 ≤ frechetSmulCost M B n * ε := by
    simpa only [frechetSmulCost,scalarProductCost,Finset.sum_mul,mul_assoc] using
      frechetSmulCost_nonneg (N:=fun k => B k * ε) m0 b0 n
  refine ⟨by rw [mul_assoc]; exact mul_nonneg (by norm_num) pos,?_,?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ n (fun v => f v x * g v x) u).unit_le_opNorm hd).trans ?_
    exact (small_smul_bound (hf x hx) (hg x hx) he (F x hx).1 (G x hx).1 n).trans
      (by rw [mul_assoc]; exact le_mul_of_one_le_left pos (by norm_num))
  · intro x hx z hz
    have tp := Real.rpow_pos_of_pos ht α
    have hp := div_nonneg (Real.rpow_nonneg (norm_nonneg (x-z)) α) tp.le
    have osc := product_osc hp he (hf x hx) (hg x hx) (hf z hz) (hg z hz)
      (F x hx).1 (G z hz).1 ((F x hx).2 z hz) ((G x hx).2 z hz) n
    rw [← Real.norm_eq_abs]
    apply (le_div_iff₀' tp).mp
    rw [mul_div_assoc]
    have ev := (iteratedFDeriv ℝ n (fun v => f v x * g v x) u -
      iteratedFDeriv ℝ n (fun v => f v z * g v z) u).unit_le_opNorm hd
    exact ev.trans osc

end Ricci5.Kummer.RealGeometry
