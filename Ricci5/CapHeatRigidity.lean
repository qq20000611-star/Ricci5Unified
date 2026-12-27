import Ricci5.CapHeatBernstein

/-! An ancient complete-cap field with bounded H-valued differentiated
fields takes values in the transverse kernel. The proof uses axial and
past-time energy inequalities, without a spectral gap or functional
calculus for an unbounded operator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {L : FibreOperator H} {c T : ℝ}

namespace HeatField
def earlier (W : HeatField L c T) (t : ℝ) (ht : t≤T) : HeatField L c t where
  value := W.value
  time := W.time
  axial := W.axial
  axial₂ := W.axial₂
  dt := fun r hr => W.dt r (hr.trans ht)
  dz := fun r hr => W.dz r (hr.trans ht)
  dzz := fun r hr => W.dzz r (hr.trans ht)
  inDomain := fun r hr => W.inDomain r (hr.trans ht)
  equation := fun r hr => W.equation r (hr.trans ht)
  continuous := W.continuous.mono (prod_mono_left (Iic_subset_Iic.mpr ht))

theorem ancient_axial₂_zero (hc : 0<c) (W V : HeatField L c T)
    (derivative : ∀ t≤T, ∀ z, V.value t z=W.axial t z)
    {U D : ℝ} (bound : ∀ t≤T, ∀ z, W.energy t z≤U) (slope : ∀ t≤T, ∀ z, V.energy t z≤D)
    (t : ℝ) (ht : t≤T) (z : ℝ) : W.axial₂ t z=0 := by
  have eqn : W.axial t=fun _ => 0 := by
    funext x
    exact ancient_axial_zero hc (W.earlier t ht) (V.earlier t ht)
      (fun r hr => derivative r (hr.trans ht)) (fun r hr => bound r (hr.trans ht))
      (fun r hr => slope r (hr.trans ht)) x
  have dz := (W.dzz t ht z).deriv
  rw [eqn,deriv_const] at dz
  exact dz.symm
end HeatField

private theorem ancient_time_zero {w v a : ℝ → H} (T M : ℝ)
    (hw : ∀ t≤T, HasDerivAt w (v t) t) (hv : ∀ t≤T, HasDerivAt v (a t) t)
    (domw : ∀ t≤T, w t∈L.domain) (domv : ∀ t≤T, v t∈L.domain)
    (evol : ∀ t (ht : t≤T), v t=L.act ⟨w t,domw t ht⟩)
    (evol' : ∀ t (ht : t≤T), a t=L.act ⟨v t,domv t ht⟩)
    (bound : ∀ t≤T, ‖w t‖^2≤M) : v T=0 := by
  let f := fun t => ‖w t‖^2
  let e := fun t => -⟪w t,v t⟫
  let g := fun t => ‖v t‖^2
  have ef (t : ℝ) (ht : t≤T) : 0≤e t := by
    change 0≤ -⟪w t,v t⟫
    rw [evol t ht]
    exact neg_nonneg.mpr (L.dissipative ⟨w t,domw t ht⟩)
  have df (t : ℝ) (ht : t≤T) : HasDerivAt f (-2*e t) t := by
    simpa [f,e] using! (hw t ht).norm_sq
  have de (t : ℝ) (ht : t≤T) : HasDerivAt e (-2*g t) t := by
    have sym : ⟪w t,a t⟫=‖v t‖^2 := by
      rw [evol' t ht]
      have id := L.symmetric ⟨w t,domw t ht⟩ ⟨v t,domv t ht⟩
      rw [←evol t ht] at id
      exact id.trans (real_inner_self_eq_norm_sq _)
    convert ((hw t ht).inner ℝ (hv t ht)).neg using 1
    rw [sym,real_inner_self_eq_norm_sq]; dsimp [g]; ring
  have dg (t : ℝ) (ht : t≤T) : HasDerivAt g (2*⟪v t,a t⟫) t := (hv t ht).norm_sq
  have neg (t : ℝ) (ht : t≤T) : ⟪v t,a t⟫≤0 := by rw [evol' t ht]; exact L.dissipative ⟨v t,domv t ht⟩
  have past (s : ℝ) (hs : s≤T) : 2*(T-s)^2*g T≤M := by
    let b := fun t => f t+2*(t-s)*e t+2*(t-s)^2*g t
    have deriv (t : ℝ) (ht : t≤T) : HasDerivAt b (4*(t-s)^2*⟪v t,a t⟫) t := by
      have dt := (hasDerivAt_id t).sub_const s
      convert ((df t ht).add ((dt.const_mul 2).mul (de t ht))).add (((dt.pow 2).const_mul 2).mul (dg t ht)) using 1
      all_goals first | rfl | (simp only [id_eq,Pi.pow_apply]; ring)
    have dec : AntitoneOn b (Icc s T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun t => 4*(t-s)^2*⟪v t,a t⟫) (convex_Icc _ _)
      · exact fun t ht => (deriv t ht.2).continuousAt.continuousWithinAt
      · rw [interior_Icc]; exact fun t ht => (deriv t ht.2.le).hasDerivWithinAt
      · rw [interior_Icc]; exact fun t ht => mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg t ht.2.le)
    have out := dec (show s∈Icc s T from ⟨le_rfl,hs⟩) (show T∈Icc s T from ⟨hs,le_rfl⟩) hs
    simp only [b,sub_self,mul_zero,zero_mul,add_zero] at out
    have b1 : 0≤2*(T-s)*e T := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs)) (ef T le_rfl)
    have b0 : 0≤f T := sq_nonneg _
    linarith [bound s hs]
  by_contra ne
  have p : 0<g T := sq_pos_of_pos (norm_pos_iff.mpr ne)
  let h := 1+(|M|+1)/(2*g T)
  have hp : 1≤h := by dsimp [h]; linarith [div_nonneg (by positivity : 0≤|M|+1) (by positivity : 0≤2*g T)]
  have lower : |M|+1≤2*h*g T := by
    have id : ((|M|+1)/(2*g T))*(2*g T)=|M|+1 := div_mul_cancel₀ _ (by positivity)
    dsimp [h]; linarith
  have up := past (T-h) (by linarith)
  rw [sub_sub_cancel] at up
  have hsq : h≤h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0≤h by linarith)]
  nlinarith [le_abs_self M,mul_le_mul_of_nonneg_right hsq p.le]

/-- The Hilbert-valued derivative vanishes even in the presence of a zero mode. -/
theorem ancient_heat_time_zero (hc : 0<c) (W Z V ZV : HeatField L c T)
    (dZ : ∀ t≤T, ∀ z, Z.value t z=W.axial t z)
    (dV : ∀ t≤T, ∀ z, V.value t z=W.time t z)
    (dZV : ∀ t≤T, ∀ z, ZV.value t z=V.axial t z)
    {U D U' D' : ℝ} (bW : ∀ t≤T, ∀ z, W.energy t z≤U) (bZ : ∀ t≤T, ∀ z, Z.energy t z≤D)
    (bV : ∀ t≤T, ∀ z, V.energy t z≤U') (bZV : ∀ t≤T, ∀ z, ZV.energy t z≤D')
    (z : ℝ) : W.time T z=0 := by
  have nw := HeatField.ancient_axial₂_zero hc W Z dZ bW bZ
  have nv := HeatField.ancient_axial₂_zero hc V ZV dZV bV bZV
  have E (t : ℝ) (ht : t≤T) : V.value t z=L.act ⟨W.value t z,W.inDomain t ht z⟩ := by
    rw [dV t ht z,W.equation t ht z,nw t ht z,smul_zero,zero_add]
  have D (t : ℝ) (ht : t≤T) : V.time t z=L.act ⟨V.value t z,V.inDomain t ht z⟩ := by
    rw [V.equation t ht z,nv t ht z,smul_zero,zero_add]
  have zero := ancient_time_zero (L:=L) T U (w:=fun t => W.value t z)
    (v:=fun t => V.value t z) (a:=fun t => V.time t z)
    (fun t ht => by change HasDerivAt (fun q => W.value q z) (V.value t z) t; rw [dV t ht z]; exact W.dt t ht z) (fun t ht => V.dt t ht z)
    (fun t ht => W.inDomain t ht z) (fun t ht => V.inDomain t ht z) E D (fun t ht => bW t ht z)
  exact (dV T le_rfl z).symm.trans zero

/-- Both the time derivative of W and its second axial derivative vanish
on a complete ancient product model. Simultaneous L² orthogonality to
the transverse kernel then annihilates W itself. -/
theorem ancient_kernel_rigidity (hc : 0<c) (W Z V ZV : HeatField L c T)
    (dZ : ∀ t≤T, ∀ z, Z.value t z=W.axial t z)
    (dV : ∀ t≤T, ∀ z, V.value t z=W.time t z)
    (dZV : ∀ t≤T, ∀ z, ZV.value t z=V.axial t z)
    {U D U' D' : ℝ} (bW : ∀ t≤T, ∀ z, W.energy t z≤U) (bZ : ∀ t≤T, ∀ z, Z.energy t z≤D)
    (bV : ∀ t≤T, ∀ z, V.energy t z≤U') (bZV : ∀ t≤T, ∀ z, ZV.energy t z≤D')
    (orth : ∀ z, ∀ u : L.domain, L.act u=0 → ⟪W.value T z,(u:H)⟫=0)
    (z : ℝ) : W.value T z=0 := by
  have ht := ancient_heat_time_zero hc W Z V ZV dZ dV dZV bW bZ bV bZV z
  rw [W.equation T le_rfl z,HeatField.ancient_axial₂_zero hc W Z dZ bW bZ T le_rfl z,
    smul_zero,zero_add] at ht
  exact inner_self_eq_zero.mp (orth z _ ht)

end Ricci5.Kummer.CapHeat
