import Ricci5.MovingCapShortTime
import Mathlib.Analysis.Normed.Operator.Banach

/-! Finite-strip Dirichlet solvability with a lower-order fibre constraint.
Eliminating the section produces a Neumann series on the multiplier space.
All inverses and both equations are established for the solution operator. -/
noncomputable section
namespace Ricci5.PeriodMoments

variable {X Y Λ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- P is the ordinary, unprojected Dirichlet operator on zero initial
and lateral data. D and N include the signed inverse of the moment Gram
matrix, on forcing and lower-order section jets respectively. -/
theorem projected_dirichlet_of_unit (P : X ≃L[ℝ] Y) (M : Λ →L[ℝ] Y) (D : Y →L[ℝ] Λ) (N : X →L[ℝ] Λ)
    (unit : IsUnit (1-N.comp (P.symm.toContinuousLinearMap.comp M))) :
    ∃ W : Y →L[ℝ] X, ∃ V : Y →L[ℝ] Λ, ∀ f : Y,
      P (W f)=f+M (V f) ∧ V f=D f+N (W f) ∧
      ∀ w v, P w=f+M v → v=D f+N w → w=W f ∧ v=V f := by
  let S := P.symm.toContinuousLinearMap
  obtain ⟨U,uval⟩ := unit
  let V : Y →L[ℝ] Λ := (↑(U⁻¹) : Λ →L[ℝ] Λ).comp (D+N.comp S)
  let W : Y →L[ℝ] X := S.comp (ContinuousLinearMap.id ℝ Y + M.comp V)
  have ue (v : Λ) : (U : Λ →L[ℝ] Λ) v=v-N (S (M v)) := by rw [uval]; rfl
  have left (v : Λ) : (↑(U⁻¹) : Λ →L[ℝ] Λ) ((U : Λ →L[ℝ] Λ) v)=v :=
    congrArg (fun K : Λ →L[ℝ] Λ => K v) U.inv_val
  have right (v : Λ) : (U : Λ →L[ℝ] Λ) ((↑(U⁻¹) : Λ →L[ℝ] Λ) v)=v :=
    congrArg (fun K : Λ →L[ℝ] Λ => K v) U.val_inv
  have sw (f : Y) : W f=S (f+M (V f)) := rfl
  have sv (f : Y) : (U : Λ →L[ℝ] Λ) (V f)=D f+N (S f) := right _
  refine ⟨W,V,?_⟩
  intro f
  refine ⟨P.apply_symm_apply _,?_,?_⟩
  · have eqn := sv f
    rw [ue] at eqn
    rw [sw,S.map_add,N.map_add]
    exact (sub_eq_iff_eq_add.mp eqn).trans (add_assoc ..)
  · intro w v hw hv
    have ew : w=S (f+M v) := (P.symm_apply_apply w).symm.trans (congrArg P.symm hw)
    have ev : (U : Λ →L[ℝ] Λ) v=D f+N (S f) := by
      rw [ue,sub_eq_iff_eq_add]
      rw [ew,S.map_add,N.map_add,←add_assoc] at hv
      exact hv
    have eqv : v=V f := (left v).symm.trans (congrArg (↑(U⁻¹) : Λ →L[ℝ] Λ) ev)
    exact ⟨ew.trans (by rw [eqv,sw]),eqv⟩

variable [CompleteSpace Λ]

theorem projected_dirichlet (P : X ≃L[ℝ] Y) (M : Λ →L[ℝ] Y) (D : Y →L[ℝ] Λ) (N : X →L[ℝ] Λ)
    (small : ‖N.comp (P.symm.toContinuousLinearMap.comp M)‖<1) :
    ∃ W : Y →L[ℝ] X, ∃ V : Y →L[ℝ] Λ, ∀ f : Y,
      P (W f)=f+M (V f) ∧ V f=D f+N (W f) ∧
      ∀ w v, P w=f+M v → v=D f+N w → w=W f ∧ v=V f := by
  exact projected_dirichlet_of_unit P M D N (isUnit_one_sub_of_norm_lt_one small)

/-- A fixed coefficient bound and the positive short-strip gain are enough
to choose a single interval length valid for every smaller strip. -/
theorem short_feedback {B γ α : ℝ} (hγ : 0<γ) (hα : α<1) :
    ∃ h₀ : ℝ, 0<h₀ ∧ h₀≤1 ∧ ∀ h∈Set.Ioo 0 h₀, B*h^(γ*(1-α))<1 := by
  have ep : 0<γ*(1-α) := mul_pos hγ (sub_pos.mpr hα)
  have hc : Continuous (fun h : ℝ => B*h^(γ*(1-α))) :=
    continuous_const.mul (Real.continuous_rpow_const (by positivity))
  have near : {h : ℝ | B*h^(γ*(1-α))<1}∈nhds 0 :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp [Real.zero_rpow ep.ne'])
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro h hh
  apply b
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh.1]
  exact hh.2.trans_le (min_le_left _ _)

end Ricci5.PeriodMoments
