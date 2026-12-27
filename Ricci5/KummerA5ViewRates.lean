import Ricci5.KummerA5View
import Ricci5.KummerA5Perturb

/-! # A uniform C¹ expansion on compact sets of rescaled coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c D r s y M : ℝ} {j : ℕ}

theorem Chart.correction (a : Chart p c D r s y) (w : b.atEvent c) (e : Errors p b) (h : ‖e‖ ≤ M)
    (i : Fin 2) (l : j ≤ 1) :
    |chain (fields e i) j (zoom p c r s y)| ≤ M * p.ρ c (zoom p c r s y)^(p.w-j) := by
  have z := a.centre
  have u := ((X.near_pi e i).mono h c w z).sup
  interval_cases j
  · simpa [deg,chain] using u .v _ z.self
  simpa [deg,chain] using u .z _ z.self

theorem correction_rate (a : Chart p c D r s y) (u : b.atEvent c)
    (e : Errors p b) (h : ‖e‖ ≤ M) (i : Fin 2) (l : j ≤ 1) :
    |view e c i j r s y - view (0 : Errors p b) c i j r s y| ≤
      M*(D+1)^(p.w-j)*r^(p.w-p.d i) := by
  rw [view_expand _ _ _ l,view_seed _ _ _ _ l,←sub_div,add_sub_cancel_left]
  exact a.scale l ((norm_nonneg _).trans h) (d_lt _ _).le (a.correction u e h i l)

theorem seed_rate (p : Params) (u : b.atEvent c) (w : 1 ≤ D) (i : Fin 2) (l : j ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃r s y⦄, Chart p c D r s y →
      |view (0 : Errors p b) c i j r s y - model p b c i j s y| ≤ C * r^(gain b) := by
  have t := d_low p i l
  obtain ⟨A,d,k⟩ := (remainder_smooth p b c i).order_bound (remainder_vanish p u i)
    (j:=j) (by omega)
  let q : ℝ := ((p.d i + gain b : ℕ):ℝ)
  have x : 0 < D+1 := by linarith
  refine ⟨A*(D+1)^(q-j),by positivity,?_⟩
  intro r s y a
  have z := a.centre
  have t₁ := k z.pos (z.small.le.trans (p.radius.2.trans (by norm_num))) _ (Box.of_mem c z.mem)
  have g : (p.d i:ℝ) ≤ q := by unfold q; push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) (gain b))]
  have m := a.scale l d.le g t₁
  rw [show q-p.d i = (gain b:ℝ) by unfold q; push_cast; ring,Real.rpow_natCast] at m
  have v := zoom_pos p i j a.pos
  rw [view_seed _ _ _ _ l,model]
  refine le_trans (le_of_eq (congrArg abs ?_)) m
  rw [remainder,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    zoom_monomial]
  field_simp

theorem uniform_view (p : Params) (u : b.atEvent c) (w : 1 ≤ D) (i : Fin 2) (l : j ≤ 1)
    (M : ℝ) {ε : ℝ} (d : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M → ∀ s ∈ Ioc (0:ℝ) 1,
      ∀ y : ℝ, |y| ≤ D → |view e c i j r s y - model p b c i j s y| < ε := by
  obtain ⟨C,k,z⟩ := seed_rate p u w i l
  have h := (zero_rpow (sub_pos.mpr (d_lt p i))).const_mul (M*(D+1)^(p.w-j))
  have g := (zero_rpow (show (0:ℝ) < gain b by exact_mod_cast gain_pos b)).const_mul C
  have t := h.add g
  simp only [mul_zero,zero_add,Real.rpow_natCast] at t
  filter_upwards [charts p c w,t.eventually (gt_mem_nhds d)] with r a v e m s x y b'
  have r₁ := a _ x _ b'
  exact (abs_sub_le _ (view (0 : Errors p b) c i j r s y) _).trans_lt
    ((add_le_add (correction_rate r₁ u e m i l) (z r₁)).trans_lt v)

end Ricci5.Kummer.Terminal
