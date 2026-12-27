import Ricci5.KummerA4ZeroSet

/-! # Transversality and the signed leading coefficients on either side -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

theorem transverse {b : Pattern} (a : b.atEvent c) (l : x ∈ rootsH p.a p.n) (M : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A →
      ∀ e : Errors p b, ‖e‖ ≤ M*A →
        A*m*par p t^(p.n-1) ≤ |corrected A e 0 .z (t,rootAt A e c x t)| ∧
        A*m*par p t^p.k ≤ |corrected A e 1 .v (t,rootAt A e c x t)| := by
  obtain ⟨δ,m,k,_,i,h⟩ := stable_view a l M
  refine ⟨m,i,?_⟩
  filter_upwards [late_time p,(par_lim p).eventually (h δ k le_rfl)] with t j w A d e v
  have g := w _ (relative_bound d v)
  obtain ⟨u,q⟩ := g.2 _ (g.1.track_spec i).1
  rw [view_first,Params.d_zero,zoom,mul_one,par_time j.2.1.le,abs_div,
    abs_of_pos (pow_pos j.2.2.1 _),le_div_iff₀ (pow_pos j.2.2.1 _)] at u
  rw [view_value,Params.d_one,zoom,mul_one,par_time j.2.1.le,abs_div,
    abs_of_pos (pow_pos j.2.2.1 _),le_div_iff₀ (pow_pos j.2.2.1 _)] at q
  simp only [correct_scale d,rootAt,crossing,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos d,
    mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left u d.le,mul_le_mul_of_nonneg_left q d.le⟩

theorem Data.simple (d : Data p hz) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A →
      ∀ x, corrected A e 0 .v (t,x) = 0 → corrected A e 0 .z (t,x) ≠ 0 ∧
        corrected A e 1 .v (t,x) ≠ 0 := by
  have h : ∀ᶠ t in 𝓝[<] p.T, ∀ c ∈ events z, ∀ x ∈ rootsH p.a p.n, ∀ A : ℝ, 0 < A →
      ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A →
        corrected A e 0 .z (t,rootAt A e c x t) ≠ 0 ∧
        corrected A e 1 .v (t,rootAt A e c x t) ≠ 0 := by
    rw [Finset.eventually_all]
    intro c b
    rw [Finset.eventually_all]
    intro x i
    obtain ⟨m,k,g⟩ := transverse ((mem_events hz).mp b) i d.ε
    filter_upwards [late_time p,g] with t l w A a e v
    have o := l.2.2.1
    exact ⟨abs_pos.mp (lt_of_lt_of_le (by positivity) (w A a e v).1),
      abs_pos.mp (lt_of_lt_of_le (by positivity) (w A a e v).2)⟩
  filter_upwards [late_time p,h,d.census] with t l k w A a e v x f
  obtain ⟨y,i,n,rfl⟩ := ((w A a e v).lift_iff x).mp f
  obtain ⟨c,b,u,j,rfl⟩ := mem_positions.mp i
  have g (m : Fin 2) (s : Slot) := (corrected_regular A e m).forward.deriv.period
    (corrected_regular A e m).forward.circ s t l.1
  exact ⟨((g 0 .z).zsmul n _).trans_ne (k c ((mem_events hz).mpr b) u j A a e v).1,
    ((g 1 .v).zsmul n _).trans_ne (k c ((mem_events hz).mpr b) u j A a e v).2⟩

theorem signed (a : (Pattern.pair z hz).atEvent c) (l : x ∈ rootsH p.a p.n) :
    slopeAt p (.pair z hz) c x = (-Real.sin c)^p.n * deriv (H p.a p.n) x ∧
    heightAt p (.pair z hz) c x = (-Real.sin c)^p.k * H p.a p.k x ∧
    slopeAt p (.pair z hz) c x ≠ 0 ∧ heightAt p (.pair z hz) c x ≠ 0 :=
  signed_formula a l

end Mirror

end Ricci5.Kummer.Terminal
