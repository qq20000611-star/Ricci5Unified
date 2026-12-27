import Ricci5.ProjectedDirichlet

/-! A full finite time inverse from short time control on increments
with zero past. The cumulative norms need not be mutually equivalent.
Only the last one has to recover the full norm. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Ricci5.PeriodMoments
variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {K : Λ →L[ℝ] Λ}

structure CausalSlabs (K : Λ →L[ℝ] Λ) where
  count : ℕ
  p : ℕ → Λ → ℝ
  first : ∀ v, p 0 v=0
  last : ∀ v, p count v=‖v‖
  le : ∀ j v, p j v≤‖v‖
  mono : ∀ j v, p j v≤p (j+1) v
  add : ∀ j v w, p j (v+w)≤p j v+p j w
  sub : ∀ j v w, p j (v-w)≤p j v+p j w
  extend : ∀ j v, ∃ w, p j (v-w)=0 ∧ ‖w‖≤p j v
  local_gain : ∀ j v, p j v=0 → p (j+1) (K v)≤p (j+1) v/4

namespace CausalSlabs
variable (h : CausalSlabs K)
include h
theorem step (j : ℕ) (v : Λ) :
    h.p (j+1) (K v)≤h.p (j+1) v/2+‖K‖*h.p j v := by
  obtain ⟨w,eq,hw⟩ := h.extend j v
  have e : K v=K (v-w)+K w := by rw [map_sub,sub_add_cancel]
  have new := h.local_gain j _ eq
  have old := (h.le (j+1) (K w)).trans ((K.le_opNorm w).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
  rw [e]
  exact (h.add _ _ _).trans (add_le_add (by
    linarith [h.sub (j+1) v w,h.le (j+1) w,h.mono j v]) old)

theorem powers (m j : ℕ) (v : Λ) :
    h.p j ((K^m) v)≤(3/4:ℝ)^m*(1+4*‖K‖)^j*‖v‖ := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    have one : 1≤(1+4*‖K‖)^j := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    exact (h.le j v).trans (le_mul_of_one_le_left (norm_nonneg _) one)
  | succ m ih =>
    cases j with
    | zero =>
      rw [h.first]
      positivity
    | succ j =>
      rw [pow_succ']
      apply (h.step j ((K^m) v)).trans
      refine (add_le_add (div_le_div_of_nonneg_right (ih (j+1)) (by norm_num : (0:ℝ)≤2))
        (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _))).trans ?_
      rw [pow_succ,pow_succ]
      have extra : 0≤(3/4:ℝ)^m*(1+4*‖K‖)^j*‖v‖ := by positivity
      linarith

theorem invertible [CompleteSpace Λ] : IsUnit (1-K) := by
  have sp : Summable (fun m : ℕ => K^m) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (by norm_num : 0≤(3/4:ℝ)) (by norm_num)).mul_right ((1+4*‖K‖)^h.count))
    intro m
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => by
      rw [←h.last ((K^m) v)]
      exact h.powers m _ v)
  let R := ∑' m : ℕ, K^m
  have eq : ∑' m : ℕ, K^(m+1)=R-1 := by
    rw [eq_sub_iff_add_eq]
    unfold R
    nth_rw 1 [sp.tsum_eq_zero_add]
    rw [pow_zero,add_comm]
  have r : K*R=R-1 := by
    unfold R
    rw [←sp.tsum_mul_left]
    simpa only [←pow_succ'] using! eq
  have l : R*K=R-1 := by
    unfold R
    rw [←sp.tsum_mul_right]
    simpa only [←pow_succ] using! eq
  exact ⟨⟨1-K,R,by rw [sub_mul,one_mul,r,sub_sub_cancel],by rw [mul_sub,mul_one,l,sub_sub_cancel]⟩,rfl⟩

end CausalSlabs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Λ]

theorem full_projected_dirichlet (P : X ≃L[ℝ] Y) (M : Λ →L[ℝ] Y) (D : Y →L[ℝ] Λ) (N : X →L[ℝ] Λ)
    (slabs : CausalSlabs (N.comp (P.symm.toContinuousLinearMap.comp M))) :
    ∃ W : Y →L[ℝ] X, ∃ V : Y →L[ℝ] Λ, ∀ f : Y,
      P (W f)=f+M (V f) ∧ V f=D f+N (W f) ∧
      ∀ w v, P w=f+M v → v=D f+N w → w=W f ∧ v=V f :=
  projected_dirichlet_of_unit P M D N slabs.invertible

end Ricci5.PeriodMoments
