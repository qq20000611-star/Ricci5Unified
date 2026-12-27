import Ricci5.CapAxialMaximum
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Axial Bernstein estimate for the complete-cap heat equation. The
transverse operator may be unbounded on the Hilbert space and need not
have a spectral gap. Dissipativity suffices for the axial estimate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A transverse operator on its actual linear domain in the fibre Hilbert space. -/
structure FibreOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  domain : Submodule ℝ H
  act : domain →ₗ[ℝ] H
  dissipative : ∀ v : domain, ⟪(v:H),act v⟫≤0
  symmetric : ∀ u v : domain, ⟪(u:H),act v⟫=⟪act u,(v:H)⟫

/-- Classical Hilbert-valued heat equation on every past slab up to T.
The derivatives and the equation hold at the marked endpoint as well. -/
structure HeatField (L : FibreOperator H) (c T : ℝ) where
  value : ℝ → ℝ → H
  time : ℝ → ℝ → H
  axial : ℝ → ℝ → H
  axial₂ : ℝ → ℝ → H
  continuous : ContinuousOn value.uncurry (Iic T ×ˢ (univ : Set ℝ))
  dt : ∀ t≤T, ∀ z, HasDerivAt (fun τ => value τ z) (time t z) t
  dz : ∀ t≤T, ∀ z, HasDerivAt (value t) (axial t z) z
  dzz : ∀ t≤T, ∀ z, HasDerivAt (axial t) (axial₂ t z) z
  inDomain : ∀ t≤T, ∀ z, value t z∈L.domain
  equation : ∀ t (ht : t≤T) z, time t z=c • axial₂ t z+L.act ⟨value t z,inDomain t ht z⟩

namespace HeatField
variable {L : FibreOperator H} {c T : ℝ}

def energy (W : HeatField L c T) (t z : ℝ) := ‖W.value t z‖^2
def energyT (W : HeatField L c T) (t z : ℝ) := 2*⟪W.value t z,W.time t z⟫
def energyZ (W : HeatField L c T) (t z : ℝ) := 2*⟪W.value t z,W.axial t z⟫
def energyZZ (W : HeatField L c T) (t z : ℝ) := 2*(⟪W.value t z,W.axial₂ t z⟫+‖W.axial t z‖^2)

theorem energy_continuous (W : HeatField L c T) :
    ContinuousOn W.energy.uncurry (Iic T ×ˢ (univ : Set ℝ)) := W.continuous.norm.pow 2

theorem energy_dt (W : HeatField L c T) {t : ℝ} (ht : t≤T) (z : ℝ) :
    HasDerivAt (fun τ => W.energy τ z) (W.energyT t z) t := (W.dt t ht z).norm_sq

theorem energy_dz (W : HeatField L c T) {t : ℝ} (ht : t≤T) (z : ℝ) :
    HasDerivAt (W.energy t) (W.energyZ t z) z := (W.dz t ht z).norm_sq

theorem energy_dzz (W : HeatField L c T) {t : ℝ} (ht : t≤T) (z : ℝ) :
    HasDerivAt (W.energyZ t) (W.energyZZ t z) z := by
  simpa [energyZ,energyZZ,real_inner_self_eq_norm_sq] using!
    (((W.dz t ht z).inner ℝ (W.dzz t ht z)).const_mul 2)

theorem energy_heat (W : HeatField L c T) {t : ℝ} (ht : t≤T) (z : ℝ) :
    W.energyT t z≤c*W.energyZZ t z-2*c*‖W.axial t z‖^2 := by
  simp only [energyT,energyZZ,W.equation t ht z,inner_add_right,real_inner_smul_right]
  linarith [L.dissipative ⟨W.value t z,W.inDomain t ht z⟩]

theorem axial_Bernstein (hc : 0<c) (W V : HeatField L c T)
    (derivative : ∀ t≤T, ∀ z, V.value t z=W.axial t z)
    {s U D : ℝ} (hs : s≤T) (bound : ∀ t≤T, ∀ z, W.energy t z≤U)
    (slope : ∀ t∈Icc s T, ∀ z, V.energy t z≤D) (z : ℝ) :
    W.energy T z+2*c*(T-s)*V.energy T z≤U := by
  let b := fun t x => W.energy t x+2*c*(t-s)*V.energy t x
  let bt := fun t x => W.energyT t x+2*c*V.energy t x+2*c*(t-s)*V.energyT t x
  let bz := fun t x => W.energyZ t x+2*c*(t-s)*V.energyZ t x
  let bzz := fun t x => W.energyZZ t x+2*c*(t-s)*V.energyZZ t x
  apply FlatHeat.axial_maximum (f:=b) (ft:=bt) (fz:=bz) (fzz:=bzz) (M:=U+2*c*(T-s)*D) hc.le hs
  · have range : Icc s T ×ˢ (univ : Set ℝ) ⊆ Iic T ×ˢ univ := prod_mono_left (fun _ ht => ht.2)
    exact (W.energy_continuous.mono range).add
      ((show ContinuousOn (fun p : ℝ×ℝ => 2*c*(p.1-s)) _ by fun_prop).mul (V.energy_continuous.mono range))
  · intro t ht x
    have nn : 0≤2*c*(t-s) := mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)
    have up : 2*c*(t-s)≤2*c*(T-s) := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht.2)]
    exact add_le_add (bound t ht.2 x) (mul_le_mul up (slope t ht x) (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hs)))
  · intro x; simpa [b] using! bound s hs x
  · intro t ht x
    have d := (((hasDerivAt_id t).sub_const s).const_mul (2*c)).mul (V.energy_dt ht.2 x)
    simpa [b,bt,add_assoc] using! (W.energy_dt ht.2 x).add d
  · intro t ht x
    exact (W.energy_dz ht.2 x).add ((V.energy_dz ht.2 x).const_mul _)
  · intro t ht x
    exact (W.energy_dzz ht.2 x).add ((V.energy_dzz ht.2 x).const_mul _)
  · intro t ht x
    have hW := W.energy_heat ht.2 x
    have hV := V.energy_heat ht.2 x
    have nn : 0≤2*c*(t-s) := mul_nonneg (by positivity) (sub_nonneg.mpr ht.1.le)
    have deriv : V.energy t x=‖W.axial t x‖^2 := congrArg (fun v : H => ‖v‖^2) (derivative t ht.2 x)
    dsimp only [bt,bzz]
    rw [deriv]
    have dv : V.energyT t x≤c*V.energyZZ t x :=
      hV.trans (sub_le_self _ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left dv nn]

theorem ancient_axial_zero (hc : 0<c) (W V : HeatField L c T)
    (derivative : ∀ t≤T, ∀ z, V.value t z=W.axial t z)
    {U D : ℝ} (bound : ∀ t≤T, ∀ z, W.energy t z≤U) (slope : ∀ t≤T, ∀ z, V.energy t z≤D)
    (z : ℝ) : W.axial T z=0 := by
  by_contra hn
  have pos : 0<V.energy T z := by
    rw [energy,derivative T le_rfl z]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  let h := (|U|+1)/(2*c*V.energy T z)
  have h0 : 0<h := div_pos (by positivity) (by positivity)
  have B := axial_Bernstein hc W V derivative (s:=T-h) (by linarith) bound (fun t ht => slope t ht.2) z
  rw [sub_sub_cancel] at B
  have e : 2*c*h*V.energy T z=|U|+1 := by dsimp [h]; field_simp
  rw [e] at B
  have nonneg : 0≤W.energy T z := sq_nonneg _
  linarith [le_abs_self U]

end HeatField
end Ricci5.Kummer.CapHeat
