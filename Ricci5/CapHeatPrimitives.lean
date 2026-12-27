import Ricci5.CapHeatRigidity

/-! The underlying field on the four-dimensional core need not be in L².
Only its derivatives enter the Hilbert space heat equation. Constancy of
these derivatives suffices once the underlying field is bounded. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {L : FibreOperator H} {c T : ℝ}

theorem constant_on_past {f : ℝ → H} (hf : ∀ t≤T, HasDerivAt f 0 t)
    {s : ℝ} (hs : s≤T) : f s=f T := by
  have b := Convex.norm_image_sub_le_of_norm_deriv_le (C:=0) (f:=f)
    (fun t ht => (hf t ht).differentiableAt)
    (fun t ht => by rw [(hf t ht).deriv,norm_zero]) (convex_Iic T)
    (show T∈Iic T from mem_Iic.mpr le_rfl) (show s∈Iic T from hs)
  apply sub_eq_zero.mp
  simpa using! b

theorem bounded_affine_past {f : ℝ → H} {v : H} {M : ℝ}
    (df : ∀ t≤T, HasDerivAt f v t) (bd : ∀ t≤T, ‖f t‖≤M) : v=0 := by
  by_contra hn
  have pos := norm_pos_iff.mpr hn
  have mp : 0≤M := (norm_nonneg _).trans (bd T le_rfl)
  let h := (2*M+1)/‖v‖
  have hp : 0<h := by unfold h; positivity
  have hs : T-h≤T := sub_le_self _ hp.le
  have eq := constant_on_past (T:=T) (f:=fun r => f r - r • v)
    (fun t ht => by simpa using! (df t ht).sub (((hasDerivAt_id t).smul_const v))) hs
  have diff : f T-f (T-h)=h • v := by
    rw [sub_smul] at eq
    rw [sub_eq_iff_eq_add.mp eq]
    abel
  have b := (norm_sub_le (f T) (f (T-h))).trans (add_le_add (bd T le_rfl) (bd _ hs))
  rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos hp,show h*‖v‖=2*M+1 from div_mul_cancel₀ _ pos.ne'] at b
  linarith

/-- A bounded primitive of a constant second derivative forces that derivative to vanish.
The first derivative is not assumed bounded. -/
theorem bounded_quadratic {f v : ℝ → H} {w : H} {M : ℝ}
    (df : ∀ z, HasDerivAt f (v z) z) (dv : ∀ z, HasDerivAt v w z)
    (bd : ∀ z, ‖f z‖≤M) : w=0 := by
  have d (z : ℝ) : HasDerivAt (fun r => v r - r • w) 0 z := by
    simpa using! (dv z).sub ((hasDerivAt_id z).smul_const w)
  have shift (z : ℝ) : v (z+1)-v z=w := by
    have eq := is_const_of_deriv_eq_zero (f:=fun r => v r - r • w)
      (fun r => (d r).differentiableAt) (fun r => (d r).deriv) (z+1) z
    rw [add_smul,one_smul] at eq
    rw [sub_eq_iff_eq_add.mp eq]
    abel
  apply bounded_affine_past (f:=fun z => f (z+1)-f z) (T:=0) (M:=M+M)
  · intro z _
    have d' : HasDerivAt (fun y => f (y+1)) (v (z+1)) z := by
      simpa [Function.comp_def] using! (df (z+1)).scomp z ((hasDerivAt_id z).add_const 1)
    rw [←shift z]
    exact d'.sub (df z)
  · exact fun z _ => (norm_sub_le _ _).trans (add_le_add (bd _) (bd _))

structure AxialPair (L : FibreOperator H) (c T : ℝ) where
  W : HeatField L c T
  Z : HeatField L c T
  dz : ∀ t≤T, ∀ z, Z.value t z=W.axial t z
  U : ℝ
  D : ℝ
  bound : ∀ t≤T, ∀ z, W.energy t z≤U
  slope : ∀ t≤T, ∀ z, Z.energy t z≤D

theorem AxialPair.axial_constant (p : AxialPair L c T) (hc : 0<c) (x y : ℝ) :
    p.W.value T x=p.W.value T y :=
  is_const_of_deriv_eq_zero (fun z => (p.W.dz T le_rfl z).differentiableAt)
    (fun z => (p.W.dz T le_rfl z).deriv.trans
      (HeatField.ancient_axial_zero hc p.W p.Z p.dz p.bound p.slope z)) x y

theorem AxialPair.time_constant (p q : AxialPair L c T) (hc : 0<c)
    (dt : ∀ t≤T, ∀ z, q.W.value t z=p.W.time t z) (z : ℝ) {s : ℝ} (hs : s≤T) :
    p.W.value s z=p.W.value T z := by
  refine constant_on_past (f:=fun r => p.W.value r z) (fun t ht => ?_) hs
  have h : p.W.time t z=0 :=
    ancient_heat_time_zero hc (p.W.earlier t ht) (p.Z.earlier t ht)
      (q.W.earlier t ht) (q.Z.earlier t ht)
      (fun r hr => p.dz r (hr.trans ht)) (fun r hr => dt r (hr.trans ht))
      (fun r hr => q.dz r (hr.trans ht))
      (fun r hr => p.bound r (hr.trans ht)) (fun r hr => p.slope r (hr.trans ht))
      (fun r hr => q.bound r (hr.trans ht)) (fun r hr => q.slope r (hr.trans ht)) z
  rw [←h]
  exact p.W.dt t ht z

end Ricci5.Kummer.CapHeat
