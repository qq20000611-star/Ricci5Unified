import Ricci5.KummerPrescribedFamily
import Ricci5.KummerExactPairStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Wedge matrix of the prescribed triple after three global exact perturbations.
The quadratic term is retained. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Matrix
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev Potentials := Fin 3 → RealCovector

def correctedTest (M : IndependentMarking) (A : Mat) (a : Potentials) (k : Fin 3) : WedgeTest :=
  M.markedTest (axis (A k)) + exactTest (a k)

def correctedGram (M : IndependentMarking) (A : Mat) (a : Potentials) (y : Resolved) : Mat :=
  let F := M.atlas.frame y
  let T := fun k => M.correctedTest A a k F.index F.parameter.val
  fun i j => formPfCross (T i) (T j) / (2 * Complex.normSq F.index.areaCoefficient)

def linearRows (M : IndependentMarking) (A : Mat) (a : Potentials) (y : Resolved) : Mat :=
  fun i j => M.wedgeMoment (a i) (axis (A j)) y

def quadraticRows (M : IndependentMarking) (a : Potentials) (y : Resolved) : Mat :=
  fun i j => M.testMoment (a i) (exactTest (a j)) y

theorem frame_direction (M : IndependentMarking) (y : Resolved) (u : Period) (v w : C2) :
    let F := M.atlas.frame y
    M.form (axis u) y (F.components.symm v) (F.components.symm w) =
      M.markedTest (axis u) F.index F.parameter.val ![v,w] := by
  intro F
  rw [M.form_in_frame (e:=axis u) rfl F (M.atlas.frame_active y)]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact (bundled_apply ((M.tip (index F.index)).field_exact _ F.index F.parameter.val) v w).symm

theorem frame_sum_direction (M : IndependentMarking) (y : Resolved) (u t : Period) (v w : C2) :
    let F := M.atlas.frame y
    M.form (axis u + axis t) y (F.components.symm v) (F.components.symm w) =
      (M.markedTest (axis u) F.index F.parameter.val +
        M.markedTest (axis t) F.index F.parameter.val) ![v,w] := by
  intro F
  have e : axis u + axis t = axis (u+t) := by ext <;> simp [axis,imaginary]
  rw [ContinuousAlternatingMap.add_apply,←M.frame_direction y u,←M.frame_direction y t,
    e,M.axis_linear,M.axis_linear,M.axis_linear]
  simp only [F,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem axis_gram_pf (M : IndependentMarking) (A : Mat) (y : Resolved) (i j : Fin 3) :
    let F := M.atlas.frame y
    let T := fun k => M.markedTest (axis (A k)) F.index F.parameter.val
    M.axisGram A y i j = formPfCross (T i) (T j) / (2 * Complex.normSq F.index.areaCoefficient) := by
  simp only [axisGram,axisSquare,formPfCross,formPf,M.frame_sum_direction,M.frame_direction,
    ←sub_div,div_div,mul_comm (2:ℝ)]

theorem corrected_expansion (M : IndependentMarking) (A : Mat) (a : Potentials) (y : Resolved) :
    M.correctedGram A a y = M.axisGram A y +
      (M.linearRows A a y + (M.linearRows A a y)ᵀ) + M.quadraticRows a y := by
  let F := M.atlas.frame y
  let S := fun k => M.markedTest (axis (A k)) F.index F.parameter.val
  let T := fun k => exactTest (a k) F.index F.parameter.val
  let c := 2 * Complex.normSq F.index.areaCoefficient
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,transpose_apply,M.axis_gram_pf]
  change formPfCross (S i + T i) (S j + T j) / c =
    formPfCross (S i) (S j) / c + (formPfCross (T i) (S j) / c +
      formPfCross (T j) (S i) / c) + formPfCross (T i) (T j) / c
  rw [←add_div,←add_div,←add_div]
  congr 1
  linarith only [wedge_variation (S i) (S j) (T i) (T j)]

end Ricci5.Kummer.Forms.IndependentMarking
