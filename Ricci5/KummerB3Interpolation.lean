import Ricci5.KummerB3Cylinder

/-!
# Recovering the parabolic exponent at a larger scale

All estimates are for pairs of points. The shift of centre in the small
cylinder argument always chooses the later point.
-/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection.Terminal
variable (t : Terminal) {T c K R r : ℝ} {w : Axial → Scales} {f : Axial → ℝ}
  {x y : Axial}

/-- A local statement can be restricted to any set in the lifted circle chart. -/
structure Local (T c K : ℝ) (w : Axial → Scales) (f : Axial → ℝ)
    (x : Axial) : Prop where
  time : x.2 < T
  scales : t.At (w x) (radius T x)
  bound : ParBound (back x (c*(w x).a)) (c*(w x).a) t.α f (K*(w x).rhs)

def size (K : ℝ) := K*t.bound
def zoomConst (c K : ℝ) :=
  2*t.size K*(2^(t.target+t.loss))*((t.C/c)^t.α + 2^t.α + 1)

theorem size_nn (hK : 0 ≤ K) : 0 ≤ t.size K := mul_nonneg hK t.bound_pos.le
theorem zoomConst_nn (hc : 0 < c) (hK : 0 ≤ K) : 0 ≤ t.zoomConst c K := by
  have := t.size_nn hK
  have := t.cpos
  unfold zoomConst
  positivity

theorem local_value (hc : 0 < c) (hK : 0 ≤ K) (h : t.Local T c K w f x) :
    |f x| ≤ t.size K*(radius T x)^(t.target+t.loss) := by
  have hi := h.bound.value x (mem_back x (mul_pos hc (w x).pos).le)
  exact hi.trans ((mul_le_mul_of_nonneg_left (t.rhs_power h.scales) hK).trans_eq
    (mul_assoc _ _ _).symm)

theorem local_sup (hc : 0 < c) (hK : 0 ≤ K) (h : t.Local T c K w f x) :
    |f x| ≤ t.size K*(radius T x)^t.target := by
  apply (t.local_value hc hK h).trans
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge h.scales.pos h.scales.small
    (le_add_of_nonneg_right t.loss_pos.le)) (t.size_nn hK)

theorem interpolation (hc : 0 < c) {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hr : 0 < r)
    (lower : r^(t.m+1/2) ≤ t.C*a) :
    r^(t.target+t.loss)*(d/(c*a))^t.α ≤
      (t.C/c)^t.α * r^(t.target-t.α)*d^t.α := by
  have hc' := t.cpos
  have hq : d/(c*a) ≤ (t.C/c)*d/r^(t.m+1/2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ d*(t.C*a) := by gcongr
      _ = _ := by field_simp
  have e : t.target+t.loss-(t.m+1/2)*t.α = t.target-t.α := by unfold loss; ring
  calc
    _ ≤ r^(t.target+t.loss)*((t.C/c)*d/r^(t.m+1/2))^t.α := by
      have := t.holder.le; gcongr
    _ = _ := by
      rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) hd,
        ← rpow_mul hr.le, ← e,rpow_sub hr]
      ring

private theorem pair_far (hc : 0 < c) (hK : 0 ≤ K)
    (hx : t.Local T c K w f x) (hy : t.Local T c K w f y)
    (h : radius T x/2 < pd x y) :
    |f x-f y| ≤ t.zoomConst c K * (max (radius T x) (radius T y))^(t.target-t.α) *
      (pd x y)^t.α := by
  have h1 := t.size_nn hK
  have h2 := t.cpos
  have h3 := pd_nn x y
  have h4 := hx.scales.pos
  have h5 := hy.scales.pos
  have h6 := t.target_gt
  let r := max (radius T x) (radius T y)
  have hr : 0 < r := lt_of_lt_of_le h4 (le_max_left _ _)
  have he : r ≤ 2*pd x y + pd x y := by
    have h' := radius_lipschitz hy.time.le hx.time.le
    rw [pd_symm] at h'
    exact max_le (by linarith) (by linarith)
  have hz : 2*t.size K * (3:ℝ)^t.α ≤ t.zoomConst c K := by
    have h8 : (3:ℝ)^t.α ≤ 2^t.α + 1 := by
      rw [show (3:ℝ) = 2+1 by norm_num]
      simpa using Real.rpow_add_le_add_rpow (by norm_num : (0:ℝ) ≤ 2)
        zero_le_one t.holder.le t.exponent.le
    have h9 := one_le_rpow (show (1:ℝ) ≤ 2 by norm_num)
      (add_nonneg t.target_pos.le t.loss_pos.le)
    unfold zoomConst
    apply mul_le_mul (le_mul_of_one_le_right (by positivity) h9) _ (by positivity) (by positivity)
    linarith [show 0 ≤ (t.C/c)^t.α by positivity]
  calc
    _ ≤ |f x|+|f y| := abs_sub _ _
    _ ≤ t.size K*(radius T x)^t.target + t.size K*(radius T y)^t.target :=
      add_le_add (t.local_sup hc hK hx) (t.local_sup hc hK hy)
    _ ≤ t.size K*r^t.target + t.size K*r^t.target := by
      have := t.target_pos.le
      have hx' : radius T x ≤ r := le_max_left _ _
      have hy' : radius T y ≤ r := le_max_right _ _
      gcongr
    _ = 2*t.size K * r^(t.target-t.α)*r^t.α := by rw [mul_assoc,← rpow_add hr,sub_add_cancel]; ring
    _ ≤ 2*t.size K * r^(t.target-t.α)*(3*pd x y)^t.α := by
      have := t.holder.le
      gcongr; linarith
    _ = (2*t.size K * (3:ℝ)^t.α)*r^(t.target-t.α)*(pd x y)^t.α := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) h3]; ring
    _ ≤ _ := by gcongr

private theorem close_pair (hc : 0 < c) (hK : 0 ≤ K)
    (hx : t.Local T c K w f x) (hy : t.Local T c K w f y)
    (h : pd x y ≤ radius T x/2) (later : y.2 ≤ x.2) :
    |f x-f y| ≤ t.zoomConst c K * (max (radius T x) (radius T y))^(t.target-t.α) *
      (pd x y)^t.α := by
  have h1 := t.size_nn hK
  have h2 := t.cpos
  have h3 := pd_nn x y
  have h4 := hx.scales.pos
  have h5 := hy.scales.pos
  have h6 := t.target_gt
  have h7 := (w x).pos
  let k := 2*t.size K*2^(t.target+t.loss)
  have hk : 0 ≤ k := by unfold k; positivity
  have h8 : t.size K ≤ k := by
    have hh := one_le_rpow (show (1:ℝ) ≤ 2 by norm_num)
      (add_nonneg t.target_pos.le t.loss_pos.le)
    exact le_trans (by linarith : t.size K ≤ 2*t.size K)
      (le_mul_of_one_le_right (by positivity) hh)
  have hz : k * (t.C/c)^t.α ≤ t.zoomConst c K :=
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity :
      0 ≤ (2:ℝ)^t.α)).trans (le_add_of_nonneg_right zero_le_one)) hk
  have pre : |f x-f y| ≤ k * (radius T x)^(t.target+t.loss) *
      (pd x y/(c*(w x).a))^t.α := by
    by_cases hsmall : pd x y ≤ c*(w x).a
    · apply (hx.bound.osc x (mem_back x (mul_pos hc h7).le) y ⟨later,hsmall⟩).trans
      have aux := mul_le_mul_of_nonneg_left (t.rhs_power hx.scales) hK
      rw [← mul_assoc] at aux
      exact mul_le_mul_of_nonneg_right
        (aux.trans (mul_le_mul_of_nonneg_right h8 (by positivity))) (by positivity)
    have h9 := one_le_rpow ((le_div_iff₀ (mul_pos hc h7)).mpr
      (by simpa using (not_le.mp hsmall).le)) t.holder.le
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h9)
    have H := (radius_compare hx.time.le hy.time.le h).2
    have mem : radius T x ≤ 2*radius T x := by linarith
    have he := add_nonneg t.target_pos.le t.loss_pos.le
    calc
      _ ≤ |f x|+|f y| := abs_sub _ _
      _ ≤ t.size K*(radius T x)^(t.target+t.loss)+t.size K*(radius T y)^(t.target+t.loss) :=
        add_le_add (t.local_value hc hK hx) (t.local_value hc hK hy)
      _ ≤ t.size K*(2*radius T x)^(t.target+t.loss)+t.size K*(2*radius T x)^(t.target+t.loss) :=
        by gcongr
      _ = _ := by rw [mul_rpow (by norm_num : (0:ℝ)≤2) h4.le]; unfold k; ring
  apply pre.trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (t.interpolation hc h7 h3 h4 hx.scales.lower) hk).trans
  rw [← mul_assoc,← mul_assoc]
  have := sub_nonneg.mpr h6.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hz (rpow_le_rpow h4.le (le_max_left _ _) this) (by positivity)
      (t.zoomConst_nn hc hK)) (by positivity)

theorem pair (hc : 0 < c) (hK : 0 ≤ K)
    (hx : t.Local T c K w f x) (hy : t.Local T c K w f y) :
    |f x-f y| ≤ t.zoomConst c K * (max (radius T x) (radius T y))^(t.target-t.α) *
      (pd x y)^t.α := by
  rcases le_total y.2 x.2 with h|h
  · exact (le_or_gt (pd x y) (radius T x/2)).elim
      (fun a => t.close_pair hc hK hx hy a h) (t.pair_far hc hK hx hy)
  · rw [abs_sub_comm, max_comm, pd_symm]
    exact (le_or_gt (pd y x) (radius T y/2)).elim
      (fun a => t.close_pair hc hK hy hx a h) (t.pair_far hc hK hy hx)

end Ricci5.Kummer.Projection.Terminal
