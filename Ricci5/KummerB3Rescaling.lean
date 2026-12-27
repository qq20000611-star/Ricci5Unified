import Ricci5.KummerB3Interpolation

/-! # Formula (3) and the Hölder estimate with the terminal point adjoined -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection.Terminal
variable (t : Terminal) {T c K b : ℝ} {w : Axial → Scales} {f : Axial → ℝ}
  {x y : Axial}

def zoomBound (c K : ℝ) := t.size K*2^t.target + t.zoomConst c K * 2^(t.target-t.α)

/-- The rescaled parabolic Hölder estimate with exponent 2m−1+β. -/
theorem rescaled (hc : 0 < c) (hK : 0 ≤ K) (hx : x.2 < T) (hb : b ≤ 1/2)
    (h : ∀ y ∈ back x (b*radius T x), t.Local T c K w f y) :
    ParBound (back (0,0) b) 1 t.α (f ∘ zoom x (radius T x))
      (t.zoomBound c K * (radius T x)^(2*t.m-1+t.β)) := by
  let r := radius T x
  have hr : 0 < r := radius_pos hx
  have hs := t.size_nn hK
  have hz := t.zoomConst_nn hc hK
  have hu (u : Axial) (hu : u ∈ back (0,0) b) :
      t.Local T c K w f (zoom x r u) ∧ radius T (zoom x r u) ≤ 2*r := by
    have mem := zoom_in x hr.le hu
    rw [mul_comm r] at mem
    have l := h _ mem
    have d : pd x (zoom x r u) ≤ radius T x / 2 :=
      mem.2.trans (by change b*r ≤ r/2; nlinarith)
    exact ⟨l, (radius_compare hx.le l.time.le d).2⟩
  have ht := t.target_pos.le
  have ht' := sub_nonneg.mpr t.target_gt.le
  constructor
  · intro u uin
    obtain ⟨h₁,h₂⟩ := hu u uin
    apply (t.local_sup hc hK h₁).trans
    calc
      _ ≤ t.size K*(2*r)^t.target := by have := h₁.scales.pos; gcongr
      _ = (t.size K*2^t.target)*r^t.target := by
        rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,mul_assoc]
      _ ≤ t.zoomBound c K*r^t.target := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity)
  · intro u uin v vin
    obtain ⟨h₁,h₂⟩ := hu u uin
    obtain ⟨k₁,k₂⟩ := hu v vin
    apply (t.pair hc hK h₁ k₁).trans
    rw [pd_zoom x hr.le,div_one]
    have hm := max_le h₂ k₂
    have hd := pd_nn u v
    have hp := h₁.scales.pos
    calc
      _ ≤ t.zoomConst c K * (2*r)^(t.target-t.α)*(r*pd u v)^t.α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (le_sup_of_le_left hp.le) hm ht') hz) (by positivity)
      _ = (t.zoomConst c K*2^(t.target-t.α))*r^t.target*(pd u v)^t.α := by
        rw [mul_rpow (by norm_num : (0:ℝ)≤2) hr.le, mul_rpow hr.le hd, rpow_sub hr]
        field_simp
      _ ≤ t.zoomBound c K*r^t.target*(pd u v)^t.α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)

def extend (T : ℝ) (f : Axial → ℝ) (x : Axial) := if x = (0,T) then 0 else f x
@[simp] theorem extend_self (T : ℝ) (f : Axial → ℝ) : extend T f (0,T) = 0 := by simp [extend]

theorem extend_before (h : x.2 < T) : extend T f x = f x := by
  have hn : x ≠ (0,T) := by rintro rfl; exact lt_irrefl _ h
  simp [extend, hn]

theorem to_terminal (hc : 0 < c) (hK : 0 ≤ K) (hx : t.Local T c K w f x) :
    |f x| ≤ t.size K * (pd x (0,T))^t.α := by
  have hl := radius_lipschitz hx.time.le (show (0,T).2 ≤ T by simp)
  have hh : radius T x ≤ pd x (0,T) := by
    have : radius T ((0,T) : Axial) = 0 := by simp [radius]
    rwa [this,zero_add] at hl
  apply (t.local_sup hc hK hx).trans
  apply mul_le_mul_of_nonneg_left _ (t.size_nn hK)
  exact (rpow_le_rpow_of_exponent_ge hx.scales.pos hx.scales.small t.target_gt.le).trans
    (rpow_le_rpow hx.scales.pos.le hh t.holder.le)

theorem boundary (hc : 0 < c) (hK : 0 ≤ K)
    (S : Set Axial) (h : ∀ x ∈ S, t.Local T c K w f x) :
    ParBound (insert (0,T) S) 1 t.α (extend T f) (t.size K + t.zoomConst c K) := by
  have hs := t.size_nn hK
  have hz := t.zoomConst_nn hc hK
  have hk := le_add_of_nonneg_right (a := t.size K) hz
  constructor
  · rintro x (rfl|hx)
    · simp [add_nonneg hs hz]
    have a := h x hx
    rw [extend_before a.time]
    exact (t.local_sup hc hK a).trans ((mul_le_of_le_one_right hs
      (rpow_le_one a.scales.pos.le a.scales.small t.target_pos.le)).trans hk)
  · intro x hx y hy
    rw [div_one]
    have hd := pd_nn x y
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · rw [sub_self,abs_zero]; positivity
    · rw [extend_self,extend_before (h y hy).time,zero_sub,abs_neg,pd_symm]
      exact (t.to_terminal hc hK (h y hy)).trans
        (mul_le_mul_of_nonneg_right hk (rpow_nonneg (pd_nn _ _) _))
    · rw [extend_self,extend_before (h x hx).time,sub_zero]
      exact (t.to_terminal hc hK (h x hx)).trans (mul_le_mul_of_nonneg_right hk (by positivity))
    · have a := h x hx
      have b := h y hy
      rw [extend_before a.time,extend_before b.time]
      apply (t.pair hc hK a b).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_right hz
        (rpow_le_one (le_max_of_le_left a.scales.pos.le)
          (max_le a.scales.small b.scales.small) (sub_nonneg.mpr t.target_gt.le))).trans
            (le_add_of_nonneg_left hs)

end Ricci5.Kummer.Projection.Terminal
