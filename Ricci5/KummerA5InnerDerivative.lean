import Ricci5.KummerA5Inner

/-! # Physical derivative bound in the crossing region for every admissible correction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c t z A M D : ℝ}

theorem zoom_back (c z : ℝ) (h : t < p.T) :
    zoom p c (par p t) 1 ((z-c)/par p t) = (t,z) := by
  rw [zoom,mul_one,par_time h.le,mul_div_cancel₀ _ (par_pos h).ne',add_sub_cancel]

theorem inner_arg (h : t < p.T) :
    z ∈ segment c (D * par p t) ↔ |(z-c)/par p t| ≤ D := by
  rw [in_segment,abs_div,abs_of_pos (par_pos h),div_le_iff₀ (par_pos h)]

theorem correction_derivative (p : Params) (a : b.atEvent c) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ e : Errors p b, ∀ i : Fin 2,
      ∀ z ∈ segment c (D*par p t),
        |fields e i .z (t,z)| ≤ C*‖e‖*(p.T-t)^((p.m:ℝ)+p.β/2) := by
  have k : 1 ≤ |D|+1 := by linarith [abs_nonneg D]
  let d := |D|+1+1
  have s : 0 < d := by unfold d; positivity
  refine ⟨d^(p.w-1),by positivity,?_⟩
  filter_upwards [late_time p,(par_lim p).eventually (charts p c k)] with t v w e i z l
  have j := v.2.1
  have q := w 1 (by simp) _ (((inner_arg j).mp l).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have g := q.correction a e le_rfl i (j:=1) le_rfl
  rw [Nat.cast_one] at g
  rw [←zoom_back c z j]
  apply (g.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow q.centre.pos.le q.fit
    (sub_nonneg.mpr (by linarith [p.large]))) (norm_nonneg _))).trans_eq
  rw [Real.mul_rpow s.le (par_pos j).le,par_rpow j,
    show (p.w-1)/2 = (p.m:ℝ)+p.β/2 by
      unfold Params.w Params.k Params.n; push_cast; ring]
  unfold d; ring

theorem single_positive (p : Params) (e : Errors p .one) (D : ℝ) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ z ∈ segment 0 (D*par p t), 0 < mag (corrected 1 e) (t,z) := by
  obtain ⟨m,d,h⟩ := inner_lower Pattern.one.atCenter p ‖e‖ D
  filter_upwards [late_time p,h] with t i f z v
  have := sub_pos.mpr i.2.1
  exact lt_of_lt_of_le (by positivity) (f 1 zero_lt_one e (by simp) _ v)

theorem single_coefficients (p : Params) (x : ℝ) :
    slopeAt p .one 0 x = (1/2:ℝ)^p.m * deriv (H p.a (2*p.m)) x ∧
      heightAt p .one 0 x = (1/2:ℝ)^p.m * H p.a (2*p.m+1) x := by
  simp [slopeAt,heightAt,model_H',model_H,Pattern.lead,Params.k,Params.n,
    show (2*p.m+1)/2 = p.m by omega]

end Ricci5.Kummer.Terminal
