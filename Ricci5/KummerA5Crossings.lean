import Ricci5.KummerA5Physical

/-! # The two displacements and the signed crossing limit in physical variables -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {A M c x r t d m : ℝ}

theorem crossing_uniform (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (M D : ℝ)
    {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
      ∀ s ∈ Icc (-D) D, dist (signedPair p b c x s) (across A e c x t s) < ε := by
  filter_upwards [late_time p,(par_lim p).eventually (signed_uniform a z M D l)]
    with t h k A y e u s v
  rw [across_eq h.2.1 y]; exact k _ (relative_bound y u) s (abs_le.mpr v)

theorem crossing_limit (a : b.atEvent c) (z : x ∈ rootsH p.a p.n)
    (l : 0 < A) (e : Errors p b) (D : ℝ) :
    TendstoUniformlyOn (across A e c x) (signedPair p b c x) (𝓝[<] p.T) (Icc (-D) D) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε v
  filter_upwards [crossing_uniform a z (‖e‖/A) D v] with t k
  exact k A l e (by rw [div_mul_cancel₀ _ l.ne'])

theorem shifts (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (l : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T,
      |seedAt p b c x t - (c+par p t*x)| ≤ C*(p.T-t)^(((gain b:ℝ)+1)/2) ∧
      ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
        |rootAt A e c x t - seedAt p b c x t| ≤ C*M*(p.T-t)^((1:ℝ)+p.β/2) := by
  obtain ⟨C,k,f⟩ := physical_displacement a z l
  refine ⟨C,k,?_⟩
  filter_upwards [late_time p,(par_lim p).eventually f] with t h w
  constructor
  · have u := w.1
    rw [←Real.rpow_natCast,par_rpow h.2.1,Nat.cast_succ] at u
    exact u
  intro A v e i
  have u := w.2 _ (relative_bound v i)
  rw [par_rpow h.2.1,show ((2:ℝ)+p.β)/2 = 1+p.β/2 by ring] at u
  exact u

theorem chart_zero (l : 0 < A) (e : Errors p b) (c y : ℝ) (h : t < p.T) :
    corrected A e 0 .v (t,c+par p t*y) = 0 ↔ chartFn (relative A e) c (par p t) y = 0 := by
  rw [chartFn,view_value,zoom,mul_one,par_time h.le,correct_scale l,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  simp [l.ne',pow_ne_zero _ (par_pos h).ne']

/-- The zero is unique on a fixed window of rescaled coordinates and is strictly inside it. -/
def IsCrossing (A : ℝ) (e : Errors p b) (c x t d : ℝ) :=
  |(rootAt A e c x t-c)/par p t-x| < d ∧
  ∀ y ∈ segment x d, corrected A e 0 .v (t,c+par p t*y) = 0 ↔
    c+par p t*y = rootAt A e c x t

theorem crossing_unique (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d, 0 < d → d ≤ δ →
      ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
        IsCrossing A e c x t d := by
  obtain ⟨δ,m,k,_,n,h⟩ := stable_view a z M
  refine ⟨δ,k,fun d i j => ?_⟩
  filter_upwards [late_time p,(par_lim p).eventually (h d i j),
      (par_lim p).eventually (track_close a z M i)] with t y v g A l e w
  have b' := relative_bound l w
  have q := y.2.2.1.ne'
  constructor
  · rw [rootAt,crossing,add_sub_cancel_left,mul_div_cancel_left₀ _ q]
    exact (g _ b').1
  intro u s
  rw [chart_zero l e _ _ y.2.1,((v _ b').1.track_spec n).2.2 u s,rootAt,crossing,
    add_right_inj,mul_right_inj' q]

theorem IsCrossing.zero {e : Errors p b} (h : IsCrossing A e c x t d) (l : t < p.T) :
    corrected A e 0 .v (t,rootAt A e c x t) = 0 := by
  have z := h.2 _ (in_segment.mpr h.1.le)
  rw [mul_div_cancel₀ _ (par_pos l).ne',add_sub_cancel] at z
  exact z.mpr rfl

end Ricci5.Kummer.Terminal
