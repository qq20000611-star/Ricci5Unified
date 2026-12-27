import Ricci5.KummerA5Zoom

/-! # Differentiating the rescaled fields and normalized error estimates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c D r s y M q : ℝ} {i : Fin 2} {j : ℕ}

theorem d_low (p : Params) (i : Fin 2) (h : j ≤ 1) : j ≤ p.d i := by
  have := p.n_ge; have := p.le_d i; omega

theorem d_lt (p : Params) (i : Fin 2) : (p.d i:ℝ) < p.w :=
  lt_of_le_of_lt (by exact_mod_cast p.d_le i) p.k_lt

theorem zoom_pos (p : Params) (i : Fin 2) (j : ℕ) (d : 0 < r) :
    0 < zoomFactor p i j r := pow_pos d _

theorem view_value (e : Errors p b) (c : ℝ) (i : Fin 2) (r s y : ℝ) :
    view e c i 0 r s y = corePair e i .v (zoom p c r s y)/r^p.d i := rfl

theorem view_first (e : Errors p b) (c : ℝ) (i : Fin 2) (r s y : ℝ) :
    view e c i 1 r s y = corePair e i .z (zoom p c r s y)/r^(p.d i-1) := rfl

theorem core_deriv (e : Errors p b) (i : Fin 2) : Classical p (corePair e i) :=
  (seed_plus 1 i (e i)).forward.deriv

theorem core_period (e : Errors p b) (i : Fin 2) (j : Slot) : periodic p (corePair e i j) :=
  (core_deriv e i).period (seed_plus 1 i (e i)).forward.circ j

theorem view_diff (e : Errors p b) (c : ℝ) (i : Fin 2) (d : 0 < r)
    (t : p.T-r^2*s ∈ p.I) (y : ℝ) :
    HasDerivAt (view e c i 0 r s) (view e c i 1 r s y) y := by
  have h := ((core_deriv e i).space _ t (c+r*y)).comp y
    (((hasDerivAt_id' y).const_mul r).const_add c)
  refine (h.div_const (r^p.d i)).congr_deriv ?_
  rw [view_first,zoom,mul_one,←pow_sub_mul_pow r (d_low p i (le_refl 1)),pow_one]
  field_simp

theorem view_expand (e : Errors p b) (c : ℝ) (i : Fin 2) (l : j ≤ 1) (r s y : ℝ) :
    view e c i j r s y = (seedHeat p b i j (zoom p c r s y) +
      chain (fields e i) j (zoom p c r s y)) / zoomFactor p i j r := by
  interval_cases j <;> simp [view,readScale,corePair,seed,chain,bundle]

theorem view_seed (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (l : j ≤ 1) (r s y : ℝ) :
    view (0 : Errors p b) c i j r s y =
      seedHeat p b i j (zoom p c r s y) / zoomFactor p i j r := by
  rw [view_expand _ _ _ l]; interval_cases j <;> simp [fields,chain]

theorem Chart.scale (a : Chart p c D r s y) (l : j ≤ 1)
    (m : 0 ≤ M) (z : (p.d i:ℝ) ≤ q) {x : ℝ} (h : |x| ≤ M*p.ρ c (zoom p c r s y)^(q-j)) :
    |x / zoomFactor p i j r| ≤ M*(D+1)^(q-j)*r^(q-p.d i) := by
  have d := a.pos
  have u := a.centre.pos
  have e := d_low p i l
  have n : 0 ≤ q-j := sub_nonneg.mpr ((show (j:ℝ) ≤ p.d i by exact_mod_cast e).trans z)
  have w := show 0 < D+1 by linarith [a.wide]
  rw [abs_div,abs_of_pos (zoom_pos _ _ _ d)]
  apply (div_le_iff₀ (zoom_pos _ _ _ d)).mpr
  apply (h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow u.le a.fit n) m)).trans_eq
  rw [Real.mul_rpow w.le d.le,zoomFactor,←Real.rpow_natCast,Nat.cast_sub e,mul_assoc (_ * _),
    ←Real.rpow_add d,sub_add_sub_cancel,mul_assoc]

end Ricci5.Kummer.Terminal
