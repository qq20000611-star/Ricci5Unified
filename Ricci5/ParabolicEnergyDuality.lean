import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Solvability by testing the adjoint on one entire time slab. The
terminal test space can consist of finite sums of time functions times
Dirichlet sections. Only the energy inequality is needed to obtain the
initial-value weak identity for every such test. -/
noncomputable section
open Function
open scoped InnerProductSpace RealInnerProductSpace
namespace Ricci5.Parabolic
variable {X H Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [AddCommGroup Y] [Module ℝ Y]

theorem solve_from_adjoint_bound (B : Y →ₗ[ℝ] X) (d : Y →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0≤C)
    (bd : ∀ y, |d y|≤C*‖B y‖) : ∃ u : X, ‖u‖≤C ∧ ∀ y, ⟪u,B y⟫_ℝ=d y := by
  classical
  choose pre hit using fun v : LinearMap.range B => v.property
  have agree {y z : Y} (hb : B y=B z) : d y=d z := by
    have h := bd (y-z)
    rw [map_sub,map_sub,hb,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  let L : LinearMap.range B →ₗ[ℝ] ℝ :=
    { toFun := fun x => d (pre x)
      map_add' := fun x y => (agree (y:=pre (x+y)) (z:=pre x+pre y)
        (by rw [hit,map_add,hit,hit]; rfl)).trans (map_add d _ _)
      map_smul' := fun c x => (agree (y:=pre (c • x)) (z:=c • pre x)
        (by rw [hit,map_smul,hit]; rfl)).trans (map_smul d _ _) }
  have bound (x : LinearMap.range B) : ‖L x‖≤C*‖x‖ := by simpa [L,Real.norm_eq_abs,hit] using bd (pre x)
  let F := L.mkContinuous C bound
  obtain ⟨g,ext,norm⟩ := exists_extension_norm_eq (LinearMap.range B) F
  let u := (InnerProductSpace.toDual ℝ X).symm g
  refine ⟨u,?_,fun y => ?_⟩
  · change ‖(InnerProductSpace.toDual ℝ X).symm g‖≤C
    rw [LinearIsometryEquiv.norm_map,norm]
    exact F.opNorm_le_bound hc bound
  · rw [show ⟪u,B y⟫_ℝ=g (B y) from InnerProductSpace.toDual_symm_apply]
    exact (ext (B.rangeRestrict y)).trans (agree (hit _))

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem solve_from_adjoint_energy (B V : Y →ₗ[ℝ] X) (trace : Y →ₗ[ℝ] H) {K : ℝ}
    (hK : 0≤K) (energy : ∀ y, ‖V y‖^2+‖trace y‖^2≤K*⟪B y,V y⟫_ℝ)
    (f : X) (u₀ : H) : ∃ u : X, ‖u‖≤(‖f‖+‖u₀‖)*K ∧
      ∀ y, ⟪u,B y⟫_ℝ=⟪f,V y⟫_ℝ+⟪u₀,trace y⟫_ℝ := by
  let d := ((innerSL ℝ f).toLinearMap.comp V)+((innerSL ℝ u₀).toLinearMap.comp trace)
  apply solve_from_adjoint_bound B d (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hK)
  intro y
  let s := K*‖B y‖
  have sn : 0≤s := mul_nonneg hK (norm_nonneg _)
  have e : ‖V y‖^2+‖trace y‖^2≤s*‖V y‖ :=
    (energy y).trans ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hK).trans_eq (mul_assoc _ _ _).symm)
  have hv : ‖V y‖≤s := by
    by_contra! h
    nlinarith only [e,sq_nonneg ‖trace y‖,mul_pos (sub_pos.mpr h) (sn.trans_lt h)]
  have ht : ‖trace y‖≤s := by
    have h := mul_le_mul_of_nonneg_left hv sn
    nlinarith only [e,h,sq_nonneg ‖V y‖,norm_nonneg (trace y),sn]
  change |⟪f,V y⟫_ℝ+⟪u₀,trace y⟫_ℝ|≤_
  calc
    _ ≤ |⟪f,V y⟫_ℝ|+|⟪u₀,trace y⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖f‖*‖V y‖+‖u₀‖*‖trace y‖ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖f‖*s+‖u₀‖*s := add_le_add (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    _ = _ := by dsimp [s]; ring

end Ricci5.Parabolic
