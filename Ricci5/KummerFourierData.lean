import Ricci5.KummerFourierPolar
import Ricci5.KummerFourierParts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def sliceCoeff (w : Wave) (r : Bool) (f : Angle → ℝ) (x : ℝ) :=
  coeff w r (fun y => f (x,y))

def tested (w : Wave) (r : Bool) (f : Angle → ℝ) (z : Angle) :=
  trig w r z.2 * f z / weight w

theorem tested_cont (w : Wave) (r : Bool) {f : Angle → ℝ} (h : ContinuousOn f box) :
    ContinuousOn (tested w r f) box :=
  (((trig_cont w r).comp continuous_snd).continuousOn.mul h).div_const _

theorem tested_int (w : Wave) (r : Bool) (f : Angle → ℝ) :
    (fun x => ∫ y in square, tested w r f (x,y)) = sliceCoeff w r f := by
  funext x
  simp only [tested,integral_div,sliceCoeff,coeff]

theorem coeff_cont (w : Wave) (r : Bool) {f : Angle → ℝ} (h : ContinuousOn f box) :
    ContinuousOn (sliceCoeff w r f) polar := by
  rw [←tested_int]
  exact average_cont (tested_cont w r h)

def liftedCoeff (w : Wave) (f : Angle → ℝ) :=
  prolong (sliceCoeff w true f) (sliceCoeff w true (dx f))

variable {u : Form} (h : Regular u) (w : Wave)

include h in
theorem lifted_eq (j : Fin 3) {x : ℝ} (hx : x ∈ polar) :
    liftedCoeff w (u j) x = sliceCoeff w true (u j) x := by
  unfold liftedCoeff
  rw [←tested_int,←tested_int]
  apply prolong_match (tested_cont w true (h.cont j)) (tested_cont w true (h.cx j)) _ hx
  intro z hz
  exact ((h.x j z hz).const_mul (trig w true z.2)).div_const (weight w)

include h in
theorem lifted_deriv (j : Fin 3) {x : ℝ} (hx : x ∈ polar) :
    HasDerivAt (liftedCoeff w (u j)) (sliceCoeff w true (dx (u j)) x) x :=
  prolong_deriv _ (coeff_cont w true (h.cx j)) hx

def spectrum : Data where
  A := sliceCoeff w false (u 0)
  P := liftedCoeff w (u 1)
  C := liftedCoeff w (u 2)
  U := sliceCoeff w true (dx (u 1))
  V := sliceCoeff w true (dx (u 2))
  ca := coeff_cont w false (h.cont 0)
  cp := fun _ hx => (lifted_deriv h w 1 hx).continuousAt.continuousWithinAt
  cc := fun _ hx => (lifted_deriv h w 2 hx).continuousAt.continuousWithinAt
  cu := coeff_cont w true (h.cx 1)
  cv := coeff_cont w true (h.cx 2)
  dp := fun _ hx => lifted_deriv h w 1 hx
  dc := fun _ hx => lifted_deriv h w 2 hx
  pole := by
    intro x hx
    have hi : x ∈ polar := by
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> simp [polar,pi_pos.le]
    rw [lifted_eq h w 1 hi,lifted_eq h w 2 hi,sliceCoeff,sliceCoeff,←coeff_scale]
    unfold coeff
    congr 1
    exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      (fun y hy => congrArg (trig w true y * ·) (h.pole y.1 hy.1 y.2 hy.2 x hx))

theorem spectrum_rows {x : ℝ} (hx : x ∈ polar) :
    first (spectrum h w) w.m w.n x = sliceCoeff w false (exterior u 0) x ∧
    Y w.n ((spectrum h w).A x) ((spectrum h w).V x) = sliceCoeff w true (exterior u 1) x ∧
    (spectrum h w).U x + w.m*(spectrum h w).A x = sliceCoeff w true (exterior u 2) x := by
  have e₀ := coeff_sub w false (tor_cont (h.cy 2) hx) (tor_cont (h.cz 1) hx)
  have e₁ := coeff_sub w true (tor_cont (h.cz 0) hx) (tor_cont (h.cx 2) hx)
  have e₂ := coeff_sub w true (tor_cont (h.cx 1) hx) (tor_cont (h.cy 0) hx)
  rw [coeff_y h w false 2 hx,coeff_z h w false 1 hx] at e₀
  rw [coeff_z h w true 0 hx] at e₁
  rw [coeff_y h w true 0 hx] at e₂
  simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,neg_neg,sub_neg_eq_add,
    neg_mul] at e₀ e₁ e₂
  refine ⟨?_,?_,?_⟩
  · change w.m * liftedCoeff w (u 2) x - w.n * liftedCoeff w (u 1) x = _
    rw [lifted_eq h w 2 hx,lifted_eq h w 1 hx]
    exact e₀.symm
  · rw [show sliceCoeff w true (exterior u 1) x = _ from e₁]
    unfold Y
    rw [neg_mul]
    rfl
  · exact e₂.symm

theorem spectrum_vertical {x : ℝ} (hx : x ∈ polar) :
    third (spectrum h w) w.m w.n x = coeff w true (verticalRow u x) := by
  obtain ⟨_,a,b⟩ := spectrum_rows h w hx
  have e := coeff_sub w true (tor_cont (h.cext 2) hx)
    (show ContinuousOn (fun y => (-cos x) * exterior u 1 (x,y)) square from
      continuousOn_const.mul (tor_cont (h.cext 1) hx))
  rw [coeff_scale] at e
  simp only [neg_mul,sub_neg_eq_add] at e
  unfold third Z
  rw [a,b]
  exact e.symm

end Ricci5.EguchiHanson.Link.Mode
