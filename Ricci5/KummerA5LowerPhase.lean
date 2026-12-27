import Ricci5.KummerA5Directions

/-! # Lower bound on an entire punctured event neighborhood -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c M r s y : ℝ}

theorem direction_mem (h : |y| < 1) : 1-y^2 ∈ Ioc (0:ℝ) 1 := by
  have v := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs,one_pow] at v
  exact ⟨sub_pos.mpr v,sub_le_self _ (sq_nonneg _)⟩

theorem view_mag (e : Errors p b) (c : ℝ) (i : Fin 2) (d : 0 < r) (l : r ≤ 1)
    (s y : ℝ) :
    |view e c i 0 r s y| * r^p.k ≤ mag (corePair e) (zoom p c r s y) := by
  rw [view_value,abs_div,abs_of_pos (pow_pos d _)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d.le l (p.d_le i))
    (by positivity : 0 ≤ |corePair e i .v (zoom p c r s y)| / r^p.d i)).trans
  rw [div_mul_cancel₀ _ (pow_pos d _).ne']
  exact le_mag _ _ _

theorem direction_estimate (a : b.atEvent c) (p : Params) (M : ℝ) (i : Fin 2)
    {ε : ℝ} (d : 0 < ε) :
    ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M → ∀ y : ℝ, |y| < 1 →
      |view e c i 0 r (1-y^2) y - direction p b c i y| < ε := by
  filter_upwards [uniform_view p a (le_refl (1:ℝ)) i (j:=0) (by decide) M d]
    with r t e l y h
  exact t _ l _ (direction_mem h) y h.le

theorem positive_direction (a : b.atEvent c) (p : Params) (M : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M → ∀ y : ℝ, |y| < 1 →
      m*r^p.k ≤ mag (corePair e) (zoom p c r (1-y^2) y) := by
  obtain ⟨l,t,w⟩ := dir_min p a
  have u := show 0 < l/4 by positivity
  refine ⟨l/4,u,?_⟩
  filter_upwards [direction_estimate a p M 0 u,direction_estimate a p M 1 u,
    Ioo_mem_nhdsGT zero_lt_one] with r z j h e b' y d
  have k (i : Fin 2) (s : |view e c i 0 r (1-y^2) y-direction p b c i y| < l/4) :
      |direction p b c i y| < |view e c i 0 r (1-y^2) y| + l/4 := by
    rw [abs_sub_comm] at s
    linarith [abs_sub_abs_le_abs_sub (direction p b c i y) (view e c i 0 r (1-y^2) y)]
  have v : l/4 ≤ |view e c 0 0 r (1-y^2) y| ∨ l/4 ≤ |view e c 1 0 r (1-y^2) y| := by
    by_contra! g; linarith [w _ d.le,k 0 (z e b' y d),k 1 (j e b' y d),g.1,g.2]
  rcases v with m|m
  · exact (mul_le_mul_of_nonneg_right m (pow_pos h.1 _).le).trans (view_mag _ _ _ h.1 h.2.le _ _)
  exact (mul_le_mul_of_nonneg_right m (pow_pos h.1 _).le).trans (view_mag _ _ _ h.1 h.2.le _ _)

theorem lower_phase (a : b.atEvent c) (p : Params) (M : ℝ) :
    ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ e : Errors p b, ‖e‖ ≤ M →
      ∀ u ∈ p.strip, u.1 < p.T → p.ρ c u ≤ η →
        m * p.ρ c u ^ p.k ≤ mag (corePair e) u := by
  obtain ⟨m,h,d⟩ := positive_direction a p M
  obtain ⟨η,k,t⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp d
  refine ⟨η,m,k,h,fun e v u s l b' => ?_⟩
  obtain ⟨y,w,x,_⟩ := polar c s l
  have q := t (show p.ρ c u ∈ Ioc 0 η from ⟨p.ρ_pos c l,b'⟩) e v y w
  rwa [x] at q

end Ricci5.Kummer.Terminal
