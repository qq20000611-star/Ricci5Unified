import Ricci5.KummerMarkedConeForms
import Ricci5.KummerReferenceTriple

/-! Simultaneous orthonormal coordinates for a flat hyper-Kähler triple. -/
noncomputable section
open Function Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer
open Forms CanonicalForm PeriodFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Invariant hyper-Kähler data on the covering vector space, with
the orientation determined by the ordered triple I,J,IJ. -/
structure FlatHyperKahler (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  four : Module.finrank ℝ V = 4
  I : V ≃ₗᵢ[ℝ] V
  J : V ≃ₗᵢ[ℝ] V
  ii : ∀ x, I (I x) = -x
  jj : ∀ x, J (J x) = -x
  ji : ∀ x, J (I x) = -I (J x)

namespace FlatHyperKahler

variable (H : FlatHyperKahler V)

def K : V ≃ₗᵢ[ℝ] V := H.J.trans H.I

def op (i : Fin 3) : V ≃ₗᵢ[ℝ] V := ![H.I,H.J,H.K] i

def form (i : Fin 3) (x y : V) := ⟪H.op i x,y⟫_ℝ

theorem kk (x : V) : H.K (H.K x) = -x := by
  change H.I (H.J (H.I (H.J x))) = _
  rw [H.ji,H.jj,map_neg,H.ii,neg_neg]

theorem normal {A : V ≃ₗᵢ[ℝ] V} (ha : ∀ x, A (A x) = -x) (u : V) :
    ⟪u,A u⟫_ℝ = 0 := by
  have h := A.inner_map_map u (A u)
  rw [ha,inner_neg_right,real_inner_comm u (A u)] at h
  linarith

include H in
theorem unit_exists : ∃ u : V, ‖u‖ = 1 := by
  let := Module.nontrivial_of_finrank_pos (R:=ℝ) (M:=V) (by rw [H.four];decide)
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact ⟨‖x‖⁻¹ • x,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

def lin (u : V) : ℍ →ₗ[ℝ] V where
  toFun q := q.re • u + q.imI • H.I u + q.imJ • H.J u + q.imK • H.K u
  map_add' x y := by simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,
    Quaternion.imK_add,add_smul]; abel
  map_smul' r x := by simp [smul_add,smul_smul]

theorem isometric (u : V) (hu : ‖u‖ = 1) (x : ℍ) : ‖H.lin u x‖ = ‖x‖ := by
  have hI := normal H.ii u
  have hJ := normal H.jj u
  have hK := normal H.kk u
  have hIJ : ⟪H.I u,H.J u⟫_ℝ = 0 := by
    rw [←H.I.inner_map_map,H.ii,inner_neg_left]
    exact neg_eq_zero.mpr hK
  have hIK : ⟪H.I u,H.K u⟫_ℝ = 0 := (H.I.inner_map_map u (H.J u)).trans hJ
  have hJK : ⟪H.J u,H.K u⟫_ℝ = 0 := normal H.ii (H.J u)
  suffices e : ‖H.lin u x‖^2 = ‖x‖^2 from
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
    Quaternion.inner_def,Quaternion.re_mul]
  change ⟪x.re • u + x.imI • H.I u + x.imJ • H.J u + x.imK • H.K u,
    x.re • u + x.imI • H.I u + x.imJ • H.J u + x.imK • H.K u⟫_ℝ = _
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm u (H.I u),real_inner_comm u (H.J u),real_inner_comm u (H.K u),
    real_inner_comm (H.I u) (H.J u),real_inner_comm (H.I u) (H.K u),
    real_inner_comm (H.J u) (H.K u),hI,hJ,hK,hIJ,hIK,hJK,
    real_inner_self_eq_norm_sq]
  simp [norm_smul,hu,Real.norm_eq_abs,sq_abs]
  ring

variable [FiniteDimensional ℝ V]

def frame : ℍ ≃ₗᵢ[ℝ] V :=
  (⟨H.lin H.unit_exists.choose,H.isometric _ H.unit_exists.choose_spec⟩ : ℍ →ₗᵢ[ℝ] V).toLinearIsometryEquiv
    (Quaternion.finrank_eq_four.trans H.four.symm)

theorem frame_action (i : Fin 3) (x : ℍ) :
    H.frame (component i * x) = H.op i (H.frame x) := by
  change H.lin H.unit_exists.choose _ = H.op i (H.lin H.unit_exists.choose x)
  fin_cases i <;> simp [lin,op,component,imaginary,K,H.ii,H.jj,H.ji] <;> module

theorem frame_form (i : Fin 3) (x y : ℍ) :
    H.form i (H.frame x) (H.frame y) = flatForm (component i) x y := by
  rw [form,←H.frame_action,H.frame.inner_map_map]
  rfl

end FlatHyperKahler
end Ricci5.Kummer
