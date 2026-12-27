import Ricci5.EguchiHansonPeriodForm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Maurer--Cartan forms in the actual regular Euler chart. On the link
the first two orthonormal angular directions rotate with the angle ψ.
Their radial primitives give the three closed Kähler forms. -/
noncomputable section
open Set Function
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric PeriodForm

def dx (i j : Fin 4) : ℝ := (Pi.single j 1 : Space4) i

def link (x : Space4) (n : Fin 3) (j : Fin 4) : ℝ :=
  ![Real.cos (x 3)*dx 1 j+Real.sin (x 3)*Real.sin (x 1)*dx 2 j,
    -(Real.sin (x 3))*dx 1 j+Real.cos (x 3)*Real.sin (x 1)*dx 2 j,
    dx 3 j+Real.cos (x 1)*dx 2 j] n

def next : Fin 3 → Fin 3 := ![1,2,0]

def exterior (u : Space4 → Space4) (x : Space4) (i j : Fin 4) :=
  partialDeriv (fun y => u y j) i x-partialDeriv (fun y => u y i) j x

private def linkJet (x : Space4) (n : Fin 3) (k j : Fin 4) :=
  ![-Real.sin (x 3)*dx 3 k*dx 1 j+
      (Real.cos (x 3)*dx 3 k*Real.sin (x 1)+Real.sin (x 3)*Real.cos (x 1)*dx 1 k)*dx 2 j,
    -Real.cos (x 3)*dx 3 k*dx 1 j+
      (-Real.sin (x 3)*dx 3 k*Real.sin (x 1)+Real.cos (x 3)*Real.cos (x 1)*dx 1 k)*dx 2 j,
    -(Real.sin (x 1))*dx 1 k*dx 2 j] n

theorem link_smooth (n : Fin 3) (j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun y : Space4 => link y n j) := by
  rcases (show n=0 ∨ n=1 ∨ n=2 from by omega) with rfl | rfl | rfl <;> simp [link] <;> fun_prop

private theorem link_derivative (x : Space4) (n : Fin 3) (k j : Fin 4) :
    partialDeriv (fun y => link y n j) k x=linkJet x n k j := by
  have sc (i : Fin 4) := (Real.hasDerivAt_sin (x i)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) i x)
  have cc (i : Fin 4) := (Real.hasDerivAt_cos (x i)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) i x)
  let v := (Pi.single k 1 : Space4)
  have ev (i : Fin 4) : v i=dx i k := rfl
  rcases (show n=0 ∨ n=1 ∨ n=2 from by omega) with rfl | rfl | rfl
  · have d := ((cc 3).mul_const (dx 1 j)).add (((sc 3).mul (sc 1)).mul_const (dx 2 j))
    change fderiv ℝ _ x v=_
    rw [show fderiv ℝ (fun y => link y 0 j) x=_ from d.fderiv]
    simp [linkJet,v,dx,mul_comm,mul_left_comm,mul_assoc]; ring
  · have d := (((sc 3).neg).mul_const (dx 1 j)).add (((cc 3).mul (sc 1)).mul_const (dx 2 j))
    change fderiv ℝ _ x v=_
    rw [show fderiv ℝ (fun y => link y 1 j) x=_ from d.fderiv]
    simp [linkJet,v,dx,mul_comm,mul_left_comm,mul_assoc]; ring
  · have d := ((cc 1).mul_const (dx 2 j)).const_add (dx 3 j)
    change fderiv ℝ _ x v=_
    rw [show fderiv ℝ (fun y => link y 2 j) x=_ from d.fderiv]
    simp [linkJet,v,dx,mul_comm,mul_left_comm,mul_assoc]

theorem maurer_cartan (x : Space4) (n : Fin 3) (i j : Fin 4) :
    exterior (fun y => link y n) x i j= -wedge (link x (next n)) (link x (next (next n))) i j := by
  simp only [exterior,link_derivative]
  rcases (show n=0 ∨ n=1 ∨ n=2 from by omega) with rfl | rfl | rfl <;> simp [linkJet,next,link,wedge] <;> ring_nf <;>
    simp only [show Real.cos (x 3)^2=1-Real.sin (x 3)^2 by linarith [Real.sin_sq_add_cos_sq (x 3)]] <;> ring

def radialFactor (a r : ℝ) (n : Fin 3) :=
  if n=2 then r^2/4 else Real.sqrt (r^4-a^4)/4

def radialSlope (a r : ℝ) (n : Fin 3) :=
  if n=2 then r/2 else r^3/(2*Real.sqrt (r^4-a^4))

theorem radialFactor_derivative {a r : ℝ} (ha : 0<a) (hr : a<r) (n : Fin 3) :
    HasDerivAt (fun q => radialFactor a q n) (radialSlope a r n) r := by
  have h : 0<r^4-a^4 := sub_pos.mpr (pow_lt_pow_left₀ hr ha.le (by decide))
  by_cases en : n=2
  · convert (((hasDerivAt_id r).pow 2).div_const 4) using 1 <;> simp [radialFactor,radialSlope,en,Function.id_def] <;> ring
  · have d := ((((hasDerivAt_id r).pow 4).sub_const (a^4)).sqrt h.ne').div_const 4
    convert d using 1 <;> simp [radialFactor,radialSlope,en,Function.id_def] <;>
      field_simp [(Real.sqrt_pos.mpr h).ne'] <;> ring

def primitive (a : ℝ) (n : Fin 3) (x : Space4) (j : Fin 4) :=
  radialFactor a (x 0) n*link x n j

theorem triple_formula {a : ℝ} (ha : 0<a) (x : Space4) (hr : a<x 0) (n : Fin 3) (i j : Fin 4) :
    exterior (primitive a n) x i j=
      radialSlope a (x 0) n*wedge (dx 0) (link x n) i j-
        radialFactor a (x 0) n*wedge (link x (next n)) (link x (next (next n))) i j := by
  have d := (radialFactor_derivative ha hr n).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) 0 x)
  have rule (k l : Fin 4) : partialDeriv (fun y => primitive a n y l) k x =
      radialSlope a (x 0) n*dx 0 k*link x n l+
        radialFactor a (x 0) n*partialDeriv (fun y => link y n l) k x := by
    have e := d.mul ((link_smooth n l).differentiable (by simp) x).hasFDerivAt
    unfold partialDeriv
    rw [show fderiv ℝ (fun y => primitive a n y l) x=_ from e.fderiv]
    simp [dx,mul_comm,mul_left_comm,mul_assoc]; ring
  have mc := maurer_cartan x n i j
  unfold exterior at mc ⊢
  rw [rule,rule]
  unfold wedge at mc ⊢
  linear_combination (norm := ring_nf) radialFactor a (x 0) n*mc

end Ricci5.EguchiHanson.AngularForms
