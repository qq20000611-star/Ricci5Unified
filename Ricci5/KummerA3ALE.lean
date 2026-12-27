import Ricci5.EguchiHansonEndJets

/-! # The scalar Euclidean errors in a stationary order-four ALE system -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
namespace Core
open Hopf FlatCone Exterior
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Source → ℝ} {K r : ℝ}

/-- In the row of the stationary system, A₂ is the inverse-metric
    correction, A₁ the first-order coefficients and A₀ the curvature
    and connection potential. Uᵢ denotes all derivatives of order i.
    A common target is obtained by padding each block with zeros. -/
structure ALEComponent (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Source → ℝ) (K : ℝ) where
  positive : 0 < K
  smooth : ∀ x, 1 ≤ mass x → ContDiffAt ℝ 2 f x
  infinity : SmallAtInfinity f
  unit : ∀ x, mass x = 1 → |f x| ≤ K
  first : ∀ x, (1/2:ℝ)^2 ≤ mass x → DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ K
  A : Fin 3 → Source → F →L[ℝ] ℝ
  U : Fin 3 → Source → F
  equation : ∀ x, (1/2:ℝ)^2 ≤ mass x →
    lap f =ᶠ[𝓝 x] (fun y => ∑ i, A i y (U i y))
  ale : ∀ x r, 1/2 ≤ r → mass x = r^2 → ∀ i,
    DifferentiableAt ℝ (A i) x ∧ ‖A i x‖ ≤ K * r^i.val/r^6 ∧
    ‖fderiv ℝ (A i) x‖ ≤ K * r^i.val/r^7
  interior : ∀ x r, 1/2 ≤ r → mass x = r^2 → ∀ i,
    DifferentiableAt ℝ (U i) x ∧ ‖U i x‖ ≤ K/r^i.val ∧
    ‖fderiv ℝ (U i) x‖ ≤ K/r^i.val/r

namespace ALEComponent
variable (e : ALEComponent F f K)

def derivative (x : Source) (i : Fin 3) :=
  (e.A i x).comp (fderiv ℝ (e.U i) x) + (fderiv ℝ (e.A i) x).flip (e.U i x)

theorem bounds {x : Source} (hr : 1/2 ≤ r) (hm : mass x = r^2) (i : Fin 3) :
    ‖e.A i x (e.U i x)‖ ≤ K^2/r^6 ∧
    HasFDerivAt (fun y => e.A i y (e.U i y)) (e.derivative x i) x ∧
    ‖e.derivative x i‖ ≤ 2*K^2/r^7 := by
  have rpos : 0 < r := by linarith
  have hk := e.positive
  obtain ⟨ad,a,b⟩ := e.ale x r hr hm i
  obtain ⟨ud,u,v⟩ := e.interior x r hr hm i
  refine ⟨((e.A i x).le_of_opNorm_le_of_le a u).trans_eq (by field_simp),
    ad.hasFDerivAt.clm_apply ud.hasFDerivAt,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro t
  rw [derivative,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  refine (norm_add_le _ _).trans ((add_le_add
    ((e.A i x).le_of_opNorm_le_of_le a ((fderiv ℝ (e.U i) x).le_of_opNorm_le v t))
    ((fderiv ℝ (e.A i) x t).le_of_opNorm_le_of_le
      ((fderiv ℝ (e.A i) x).le_of_opNorm_le b t) u)).trans_eq ?_)
  field_simp
  ring

include e in
theorem jets : EndJets f (K+6*K^2) := by
  have hK := e.positive
  refine ⟨by positivity,e.smooth,e.infinity,fun x hx => (e.unit x hx).trans (by nlinarith),
    fun x hx => ⟨(e.first x hx).1,(e.first x hx).2.trans (by nlinarith)⟩,?_,?_⟩
  · intro x r hr hm
    have rp : 0 < r := by linarith
    rw [(e.equation x (by nlinarith)).eq_of_nhds,←Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum (fun i _ => (e.bounds (by linarith : 1/2 ≤ r) hm i).1)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    norm_num
    nlinarith
  · intro x r hr hm
    have rp : 0 < r := by linarith
    have h := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (e.bounds hr hm i).2.1)).congr_of_eventuallyEq (e.equation x (by nlinarith))
    refine ⟨h.differentiableAt,?_⟩
    rw [h.fderiv]
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum (fun i _ => (e.bounds hr hm i).2.2)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    norm_num
    linarith

end ALEComponent
end Core
end Ricci5.Kummer.MovingCap
