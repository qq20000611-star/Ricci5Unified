import Ricci5.KummerA5LowerPhase

/-! # A sharp upper witness at the unshifted Hermite root, including interval endpoints -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x M : ℝ}

theorem first_at_root (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (m : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M →
      |view e c 0 0 r 1 x| ≤ C*r := by
  let D := |x|+1
  have d : 1 ≤ D := le_add_of_nonneg_left (abs_nonneg _)
  have t : 0 < D+1 := by linarith
  obtain ⟨A,u,k⟩ := seed_rate p a d 0 (j:=0) (by decide)
  refine ⟨A+M*(D+1)^p.w,by positivity,?_⟩
  filter_upwards [charts p c d] with r y e h
  have i := y 1 (by simp) x (by unfold D; linarith)
  have i₁ := k i
  rw [(model_root a z).1,sub_zero] at i₁
  have i₂ := correction_rate i a e h 0 (j:=0) (by decide)
  rw [Params.d_zero,even_gap,Nat.cast_zero,sub_zero] at i₂
  have l : r^(gain b) ≤ r := by
    simpa using pow_le_pow_of_le_one i.pos.le i.small (gain_pos b)
  have l' := Real.rpow_le_rpow_of_exponent_ge i.pos i.small
    (show (1:ℝ) ≤ 1+p.β by linarith [p.gain.pos])
  rw [Real.rpow_one] at l'
  have q := abs_sub_le (view e c 0 0 r 1 x) (view (0 : Errors p b) c 0 0 r 1 x) 0
  rw [sub_zero,sub_zero] at q
  rw [add_mul,add_comm]
  exact q.trans (add_le_add (i₂.trans (mul_le_mul_of_nonneg_left l' (by positivity)))
    (i₁.trans (mul_le_mul_of_nonneg_left l u.le)))

theorem root_upper (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (m : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M →
      mag (corePair e) (zoom p c r 1 x) ≤ C*r^p.k := by
  obtain ⟨A,d,t⟩ := first_at_root a z m
  obtain ⟨s,l,_,g⟩ := compact_approach p a 1 0 (by decide) x M zero_lt_one
  refine ⟨A+(1+|model p b c 1 0 1 x|),by positivity,?_⟩
  filter_upwards [t,g,self_mem_nhdsWithin] with r u v i e h
  have q : 0 < r := i
  have b₁ := u e h
  have b₂ := v e h x (self_segment _ l.le)
  have b₃ : |view e c 1 0 r 1 x| ≤ 1 + |model p b c 1 0 1 x| := by
    linarith [abs_sub_abs_le_abs_sub (view e c 1 0 r 1 x) (model p b c 1 0 1 x)]
  rw [view_value,Params.d_zero,abs_div,abs_of_pos (pow_pos q _),div_le_iff₀ (pow_pos q _)] at b₁
  rw [view_value,Params.d_one,abs_div,abs_of_pos (pow_pos q _),div_le_iff₀ (pow_pos q _)] at b₃
  rw [add_mul]
  apply (mag_le _ _).trans
  exact add_le_add (b₁.trans_eq (by rw [Params.k,pow_succ]; ring)) b₃

theorem root_upper_late (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (m : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
      mag (corrected A e) (t,c+par p t*x) ≤ C*A*(p.T-t)^((p.m:ℝ)+1/2) := by
  obtain ⟨C,d,h⟩ := root_upper a z m
  refine ⟨C,d,?_⟩
  filter_upwards [late_time p,(par_lim p).eventually h] with t l k A y e i
  have f := k _ (relative_bound y i)
  rw [zoom,mul_one,par_time l.2.1.le,par_k l.2.1] at f
  rw [mag_correct y,mul_comm C,mul_assoc]; exact mul_le_mul_of_nonneg_left f y.le

end Ricci5.Kummer.Terminal
