import Ricci5.KummerB4Inverse

/-! # Quantitative positivity and inverse bounds in a physical chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def Elliptic (c : ℝ) (M : Form V) := ∀ x, c * ‖x‖^2 ≤ M x x

namespace Elliptic
variable {c : ℝ} {M N : Form V} (e : Elliptic c M)
include e
omit [FiniteDimensional ℝ V] in
theorem perturb (small : ‖N‖ ≤ c/2) : Elliptic (c/2) (M+N) := by
  intro x
  have b : |N x x| ≤ c/2 * ‖x‖^2 := by
    rw [←Real.norm_eq_abs,sq,←mul_assoc]
    exact ((N x).le_opNorm x).trans (mul_le_mul_of_nonneg_right
      ((N.le_opNorm x).trans (mul_le_mul_of_nonneg_right small (norm_nonneg x))) (norm_nonneg x))
  rw [add_apply,add_apply]
  linarith [e x,(abs_le.mp b).1]

omit [FiniteDimensional ℝ V] in
theorem positive (hc : 0 < c) (x : V) (hx : x ≠ 0) :
    0 < M x x := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (e _)

omit [FiniteDimensional ℝ V] in
theorem norm (x : V) : c * ‖x‖ ≤ ‖M x‖ := by
  by_cases z : x = 0
  · simp [z]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  rw [mul_assoc,←sq]
  exact (e x).trans ((le_abs_self _).trans ((M x).le_opNorm x))

theorem dual (hc : 0 < c) {A : Form V} {r : Sharp V} (f : DualAt A r) :
    DualAt M M.inverse := by
  have fin := (ContinuousLinearEquiv.equivOfInverse A r f.1 f.2).toLinearEquiv.finrank_eq
  have inj : Function.Injective M.toLinearMap := by
    intro x y h
    change M x = M y at h
    by_contra ne
    have a := e.norm (x-y)
    rw [map_sub,h,sub_self,norm_zero] at a
    exact (mul_pos hc (norm_sub_pos_iff.mpr ne)).not_ge a
  have bij : Function.Bijective M.toLinearMap :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fin).mp inj⟩
  let L := (LinearEquiv.ofBijective M.toLinearMap bij).toContinuousLinearEquiv
  have hi : M.inverse = L.symm.toContinuousLinearMap := ContinuousLinearMap.inverse_equiv L
  rw [hi]
  exact ⟨L.symm_apply_apply,L.apply_symm_apply⟩

omit [FiniteDimensional ℝ V] in
theorem inverse_bound (hc : 0 < c) {r : Sharp V} (f : DualAt M r) : ‖r‖ ≤ c⁻¹ := by
  apply r.opNorm_le_bound (by positivity)
  intro x
  rw [←div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
  exact (e.norm _).trans_eq (congrArg _ (f.2 _))
end Elliptic

end Ricci5.Kummer.Residual
