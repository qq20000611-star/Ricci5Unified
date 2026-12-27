import Ricci5.KummerA5Witness

/-! # Nonvanishing on every bounded inner region and the sharp attained minimum -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x D r M : ℝ}

theorem at_rho (p : Params) (c : ℝ) (D : ℝ) {q : ℝ} (i : 0 < q) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ z ∈ segment c (D*par p t), p.ρ c (t,z) ≤ q := by
  have l : Tendsto (fun t => (|D|+1)*par p t) (𝓝[<] p.T) (𝓝 0) := by
    simpa using! (tendsto_nhds_of_tendsto_nhdsWithin (par_lim p)).const_mul (|D|+1)
  filter_upwards [late_time p,l.eventually (gt_mem_nhds i)] with t h k z e
  have t₁ := h.2.2.1
  have y := (in_segment.mp e).trans (mul_le_mul_of_nonneg_right (le_abs_self _) t₁.le)
  have w := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs,mul_pow,sq_abs,par_sq h.2.1.le] at w
  apply le_trans _ k.le
  rw [←sq_le_sq₀ (p.ρ_nn _ _) (by positivity),Params.ρ_sq c (show (t,z) ∈ p.strip from h.1),
    mul_pow,par_sq h.2.1.le]
  simp only
  nlinarith [sq_abs D,mul_nonneg (abs_nonneg D) (sub_nonneg.mpr h.2.1.le),
    congrArg (· * (p.T-t)) (sq_abs D)]

theorem rho_par (p : Params) (c : ℝ) (u : Point) : par p u.1 ≤ p.ρ c u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem inner_lower (a : b.atEvent c) (p : Params) (M D : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
      ∀ z ∈ segment c (D*par p t),
        m*A*(p.T-t)^((p.m:ℝ)+1/2) ≤ mag (corrected A e) (t,z) := by
  obtain ⟨η,m,k,d,h⟩ := lower_phase a p M
  refine ⟨m,d,?_⟩
  filter_upwards [late_time p,at_rho p c D k] with t i g A j e y z l
  have b' := h _ (relative_bound j y) (t,z) i.1 i.2.1 (g z l)
  rw [mag_correct j,mul_comm m,mul_assoc,←par_k i.2.1]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ i.2.2.1.le (rho_par p c (t,z)) _) d.le).trans b') j.le

def MinRate (p : Params) (W : Phase) (A t : ℝ) (S : Set ℝ) (m C : ℝ) :=
  ∃ z ∈ S, IsMinOn (fun x => mag W (t,x)) S z ∧
    m*A*(p.T-t)^((p.m:ℝ)+1/2) ≤ mag W (t,z) ∧
    mag W (t,z) ≤ C*A*(p.T-t)^((p.m:ℝ)+1/2)

theorem inner_min (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (y : |x| ≤ D) (l : 0 ≤ M) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A →
      ∀ e : Errors p b, ‖e‖ ≤ M*A →
        MinRate p (corrected A e) A t (segment c (D*par p t)) m C := by
  obtain ⟨m,d,h⟩ := inner_lower a p M D
  obtain ⟨C,j,k⟩ := root_upper_late a z l
  refine ⟨m,C,d,j,?_⟩
  filter_upwards [late_time p,h,k] with t t₁ s q A u e i
  have v : c+par p t*x ∈ segment c (D*par p t) := by
    rw [in_segment,add_sub_cancel_left,abs_mul,abs_of_pos t₁.2.2.1,mul_comm]
    exact mul_le_mul_of_nonneg_right y t₁.2.2.1.le
  have w : ContinuousOn (fun z => mag (corrected A e) (t,z)) (segment c (D*par p t)) :=
    (mag_correct_cont A e).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => t₁.1)
  obtain ⟨z₁,b₁,b₂⟩ := isCompact_Icc.exists_isMinOn ⟨_,v⟩ w
  exact ⟨z₁,b₁,b₂,s A u e i z₁ b₁,(b₂ v).trans (q A u e i)⟩

theorem single_min (p : Params) (e : Errors p .one)
    (h : ∀ x ∈ rootsH p.a p.n, |x| ≤ D) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T,
      MinRate p (corrected 1 e) 1 t (segment 0 (D*par p t)) m C := by
  obtain ⟨x,z⟩ := rootsH_nonempty p.speed p.n (by have := p.n_ge; omega)
  obtain ⟨m,C,d,j,k⟩ := inner_min Pattern.one.atCenter z (h x z) (norm_nonneg e)
  exact ⟨m,C,d,j,k.mono fun _ v => v 1 zero_lt_one e (by simp)⟩

end Ricci5.Kummer.Terminal
