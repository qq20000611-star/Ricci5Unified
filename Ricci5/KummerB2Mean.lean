import Ricci5.KummerB2Schwarz

/-! # Uniform first differences and second order errors from derivative bounds -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

theorem scale_le {d y C : ℝ} (c : 0 ≤ C) (k : |y| ≤ C*|d|) :
    |d⁻¹*y| ≤ C := by
  rw [abs_mul,abs_inv,← div_eq_inv_mul]
  exact div_le_of_le_mul₀ (abs_nonneg _) c k

theorem scale_back {d y C : ℝ} (a : d = 0 → y = 0)
    (b : |d⁻¹*y| ≤ C) : |y| ≤ C*|d| := by
  by_cases z : d = 0
  · simp [a z,z]
  rw [abs_mul,abs_inv,← div_eq_inv_mul] at b
  exact (div_le_iff₀ (abs_pos.mpr z)).mp b

theorem mean {S : Set (Param m)} {p q : Param m} {u : Param m → ℝ}
    (s : Convex ℝ S) (a : p ∈ S) (b : q ∈ S) (d : ∀ z ∈ S, DifferentiableAt ℝ u z)
    {C : ℝ} (c : 0 ≤ C) (k : ∀ z ∈ S, ∀ i, |D u i z - D u i p| ≤ C*‖z-p‖) :
    |u q-u p-fderiv ℝ u p (q-p)| ≤ (m*C)*‖q-p‖^2 := by
  let T := S ∩ closedBall p ‖q-p‖
  have t : Convex ℝ T := s.inter (convex_closedBall ..)
  have h : ∀ z ∈ T, ‖fderiv ℝ u z - fderiv ℝ u p‖ ≤ m*(C*‖q-p‖) := by
    intro z hz
    have e : fderiv ℝ u z - fderiv ℝ u p = fderiv ℝ (fun x => u x - fderiv ℝ u p x) z := by
      rw [fderiv_fun_sub (d z hz.1) (ContinuousLinearMap.differentiableAt _),
        ContinuousLinearMap.fderiv]
    rw [e]
    apply op_bound (by positivity)
    intro i
    unfold partialDeriv
    rw [← e]
    apply (k z hz.1 i).trans
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hz.2) c
  rw [← Real.norm_eq_abs,sq,← mul_assoc,mul_assoc (m:ℝ) C]
  exact t.norm_image_sub_le_of_norm_fderiv_le' (fun z hz => d z hz.1) h
    ⟨a,mem_closedBall_self (norm_nonneg _)⟩ ⟨b,by simp [mem_closedBall,dist_eq_norm]⟩

theorem val_slope (a : Joint U R f) (k : ∀ i, Spatial U R (da f i)) :
    Val R (slope U f) := by
  intro r hr
  obtain ⟨C,c,b⟩ := Val.finite (fun i => Uniform.val (k i)) hr
  refine ⟨m*C,by positivity,?_⟩
  rintro ⟨e,j⟩ x hx
  have xx := closedBall_subset_ball hr.2 hx
  apply scale_le (by positivity)
  rw [abs_of_nonneg e.gap_nn,← Real.norm_eq_abs]
  exact (U.convex e.w).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (f:=fun p => f e.w p j x) (fun _ h => (a.smooth_p h xx j).differentiableAt (by simp))
    (fun z hz => op_bound c (fun i => b i (⟨_,z,hz⟩,j) x hx)) e.hp e.hq

theorem val_rem (a : Joint U R f) (k : ∀ i, Val R (slope U (da f i))) :
    Val R (rem U f (da f)) := by
  intro r hr
  obtain ⟨C,c,b⟩ := Val.finite k hr
  refine ⟨m*C,by positivity,?_⟩
  rintro ⟨e,j⟩ x hx
  have xx := closedBall_subset_ball hr.2 hx
  have h (z) (hz : z ∈ U.dom e.w) (i) :
      |da f i e.w z j x-da f i e.w e.p j x| ≤ C*‖z-e.p‖ := by
    have s := scale_back (d:=‖z-e.p‖) (y:=da f i e.w z j x-da f i e.w e.p j x)
      (fun eq => by rw [sub_eq_zero.mp (norm_eq_zero.mp eq),sub_self])
      (b i (⟨e.w,e.p,z,e.hp,hz⟩,j) x hx)
    simpa only [abs_of_nonneg (norm_nonneg _)] using s
  have d := mean (U.convex _) e.hp e.hq (u:=fun q => f e.w q j x)
    (fun z hz => (a.smooth_p hz xx j).differentiableAt (by simp)) c h
  rw [(a.has _ e.hp _ xx).fderiv,lin_apply] at d
  unfold rem
  rw [inv_pow]
  apply scale_le (by positivity)
  rw [abs_of_nonneg (sq_nonneg (e,j).1.gap)]
  exact d

end Ricci5.Kummer.AxialGauge
