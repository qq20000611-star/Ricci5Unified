import Ricci5.CapAxialMaximum

/-! An ancient heat subsolution on the half-line with zero data at the
origin and a global upper bound is nonpositive. A parabolic polynomial
barrier suffices, including when the final time is a boundary point. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatHeat
variable {T c M : ℝ} {f ft fz fzz : ℝ → ℝ → ℝ}

theorem half_line (hc : 0<c) (hM : 0<M)
    (con : ContinuousOn f.uncurry (Iic T ×ˢ (univ : Set ℝ)))
    (bd : ∀ t≤T, ∀ z, f t z≤M) (wall : ∀ t≤T, f t 0=0)
    (time : ∀ t≤T, ∀ z, HasDerivAt (fun τ => f τ z) (ft t z) t)
    (first : ∀ t≤T, ∀ z, HasDerivAt (f t) (fz t z) z)
    (second : ∀ t≤T, ∀ z, HasDerivAt (fz t) (fzz t z) z)
    (pde : ∀ t≤T, ∀ z, ft t z≤c*fzz t z) {x : ℝ} (hx : 0≤x) : f T x≤0 := by
  by_contra! pos
  obtain ⟨R,hr⟩ := exists_gt (max x (2*M*x/f T x))
  obtain ⟨rx,large⟩ := max_lt_iff.mp hr
  have rp : 0<R := hx.trans_lt rx
  have l := (div_lt_iff₀ pos).mp large
  let s := T-R^2/c
  have ts : s≤T := sub_le_self _ (by positivity)
  have dur : c*(T-s)=R^2 := by dsimp only [s]; rw [sub_sub_cancel,mul_div_cancel₀ _ hc.ne']
  let K := Icc s T ×ˢ Icc 0 R
  let g := fun p : ℝ×ℝ => R^2*f p.1 p.2-M*(c*(T-p.1)+(2*R*p.2-p.2^2))
  have ct : ContinuousOn g K := by
    have h : K⊆Iic T ×ˢ (univ : Set ℝ) := fun _ m => ⟨m.1.2,mem_univ _⟩
    exact (continuousOn_const.mul (con.mono h)).sub (by fun_prop)
  have m : (T,x)∈K := ⟨⟨ts,le_rfl⟩,hx,rx.le⟩
  have p : 0<g (T,x) := by
    dsimp only [g]
    nlinarith only [mul_lt_mul_of_pos_left l rp,mul_nonneg hM.le (sq_nonneg x)]
  obtain ⟨⟨t,z⟩,h,top⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,m⟩ ct
  have high := p.trans_le (top m)
  change 0<R^2*f t z-M*(c*(T-t)+(2*R*z-z^2)) at high
  change t∈Icc s T ∧ z∈Icc 0 R at h
  have ht : t≤T := h.1.2
  have e := mul_le_mul_of_nonneg_left (bd t ht z) (sq_nonneg R)
  have nn : 0≤M*(c*(T-t)) := mul_nonneg hM.le (mul_nonneg hc.le (sub_nonneg.mpr ht))
  have it : s<t := by
    apply lt_of_le_of_ne h.1.1
    intro v
    rw [←v,dur] at high
    have d : 0≤z*(2*R-z) := mul_nonneg h.2.1 (by linarith [h.2.2])
    rw [←v] at e
    linarith only [high,e,mul_nonneg hM.le d]
  have iz : z∈Ioo 0 R := by
    constructor
    · apply lt_of_le_of_ne h.2.1
      intro v
      rw [←v,wall t ht] at high
      linarith only [high,nn]
    · apply lt_of_le_of_ne h.2.2
      intro v
      rw [v] at high e
      linarith only [e,nn,high]
  have dt : HasDerivAt (fun r => g (r,z)) (R^2*ft t z+M*c) t := by
    have d := ((((hasDerivAt_id' t).const_sub T).const_mul c).add_const (2*R*z-z^2)).const_mul M
    simpa [g] using! ((time t ht z).const_mul (R^2)).sub d
  have sign : 0≤R^2*ft t z+M*c := by
    rw [←dt.deriv]
    exact past_derivative it dt.differentiableAt (fun r u =>
      top (show (r,z)∈K from ⟨⟨u.1,u.2.trans ht⟩,h.2⟩))
  have dz (y : ℝ) : HasDerivAt (fun r => g (t,r)) (R^2*fz t y-M*(2*R-2*y)) y := by
    have d := ((((hasDerivAt_id' y).const_mul (2*R)).sub ((hasDerivAt_id' y).pow 2)).const_add
      (c*(T-t))).const_mul M
    simpa [g] using! ((first t ht y).const_mul (R^2)).sub d
  have d2 : HasDerivAt (fun y => R^2*fz t y-M*(2*R-2*y)) (R^2*fzz t z+M*2) z := by
    have d := (((hasDerivAt_id' z).const_mul 2).const_sub (2*R)).const_mul M
    simpa using! ((second t ht z).const_mul (R^2)).sub d
  have peak : IsLocalMax (fun y => g (t,y)) z := by
    filter_upwards [isOpen_Ioo.mem_nhds iz] with y hy
    exact top (show (t,y)∈K from ⟨h.1,⟨hy.1.le,hy.2.le⟩⟩)
  have neg := FlatCone.line_second_nonpos peak (dz z).continuousAt
  rw [show deriv (fun y => g (t,y))=fun y => R^2*fz t y-M*(2*R-2*y) from
    funext fun y => (dz y).deriv,d2.deriv] at neg
  linarith only [sign,mul_le_mul_of_nonneg_left (pde t ht z) (sq_nonneg R),
    mul_nonpos_of_nonneg_of_nonpos hc.le neg,mul_pos hc hM]

end Ricci5.Kummer.FlatHeat
