import Ricci5.KummerA5Magnitude

/-! # A compact set of parabolic directions including horizontal approaches -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def direction (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (y : ℝ) :=
  model p b c i 0 (1-y^2) y

variable {p : Params} {b : Pattern} {c r s y : ℝ} {u : Point}

theorem dir_cont (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) :
    Continuous (direction p b c i) :=
  (model_cont p b c i 0).comp (show Continuous (fun y : ℝ => (1-y^2,y)) by fun_prop)

theorem dir_base (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (v : y^2 = 1) :
    direction p b c i y = b.lead c (p.d i)*y^(p.d i) := by
  simp [direction,v,model,poly_base,heatPoly_initial]

theorem dir_even (p : Params) (b : Pattern) (c : ℝ) (v : y^2 = 1) :
    direction p b c 0 y = b.lead c p.n := by
  rw [dir_base _ _ _ _ v,Params.d_zero,Params.n,pow_mul,v,one_pow,mul_one]

theorem dir_gap (p : Params) (e : b.atEvent c) (y : ℝ) :
    0 < |direction p b c 0 y| + |direction p b c 1 y| := by
  by_cases v : y^2 = 1
  · rw [dir_even _ _ _ v]
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr (e.nonzero _)) (abs_nonneg _)
  by_contra! l
  have i : direction p b c 0 y = 0 := abs_nonpos_iff.mp
    (by linarith [abs_nonneg (direction p b c 1 y)])
  have j : direction p b c 1 y = 0 := abs_nonpos_iff.mp
    (by linarith [abs_nonneg (direction p b c 0 y)])
  simp only [direction,model,poly_base,Params.d_zero,Params.d_one] at i j
  exact no_common_heat_root (mul_ne_zero (neg_ne_zero.mpr p.speed.ne')
    (sub_ne_zero.mpr (Ne.symm v))) p.n y
    ⟨(mul_eq_zero.mp i).resolve_left (e.nonzero _),(mul_eq_zero.mp j).resolve_left (e.nonzero _)⟩

theorem dir_min (p : Params) (e : b.atEvent c) :
    ∃ l : ℝ, 0 < l ∧ ∀ y : ℝ, |y| ≤ 1 →
      l ≤ |direction p b c 0 y| + |direction p b c 1 y| := by
  obtain ⟨z,v,k⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    ((dir_cont p b c 0).abs.add (dir_cont p b c 1).abs).continuousOn
  exact ⟨_,dir_gap p e z,fun _ h => k (abs_le.mp h)⟩

theorem polar (c : ℝ) (a : u ∈ p.strip) (l : u.1 < p.T) :
    ∃ y : ℝ, |y| < 1 ∧ zoom p c (p.ρ c u) (1-y^2) y = u ∧
      p.T-u.1 = p.ρ c u ^ 2*(1-y^2) := by
  have d := p.ρ_pos c l
  let y := (u.2-c)/p.ρ c u
  have h : p.T-u.1 = p.ρ c u ^ 2 * (1-y^2) := by
    unfold y
    rw [mul_sub,mul_one,div_pow,mul_div_cancel₀ _ (by positivity),Params.ρ_sq c a]; ring
  have j : 0 < 1-y^2 := pos_of_mul_pos_right (h ▸ sub_pos.mpr l) (sq_nonneg _)
  refine ⟨y,?_,?_,h⟩
  · rw [←sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    nlinarith
  rw [zoom,←h,sub_sub_cancel]
  unfold y
  rw [mul_div_cancel₀ _ d.ne',add_sub_cancel]

end Ricci5.Kummer.Terminal
