import Ricci5.KummerCanonicalForm
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real coordinates on two complex axes, aligned with the model basis
used in chart formulas for divergence and Riemannian volume. -/
noncomputable section
namespace Ricci5.Kummer.RealCoordinates
open CanonicalForm
abbrev Space := EuclideanSpace ℝ (Fin 4)

def components : C2 ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v.1.re,v.1.im,v.2.re,v.2.im]
  invFun a := (⟨a 0,a 1⟩,⟨a 2,a 3⟩)
  left_inv _ := rfl
  right_inv a := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl
  map_smul' r v := by funext i; fin_cases i <;> simp [Complex.real_smul]

theorem components_apply (v : C2) (k : Fin 4) : components v k=![v.1.re,v.1.im,v.2.re,v.2.im] k := rfl

def tangentBasis := (Pi.basisFun ℝ (Fin 4)).map components.symm

def modelBasis := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ Space)) ℝ).toBasis.map
  (toEuclidean (E:=Space)).symm.toLinearEquiv

def indexEquiv : Fin 4 ≃ Fin (Module.finrank ℝ Space) := finCongr (by simp [Space])

def identification : C2 ≃L[ℝ] Space :=
  (tangentBasis.equiv modelBasis indexEquiv).toContinuousLinearEquiv

theorem tangentBasis_val (i : Fin 4) :
    tangentBasis i=![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] i := by
  apply components.injective
  change components ((Pi.basisFun ℝ (Fin 4)).map components.symm i)=_
  rw [Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  ext j; fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply,components_apply,Pi.single_apply]

theorem identification_axis (i : Fin 4) :
    identification (![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] i)=modelBasis (indexEquiv i) := by
  rw [←tangentBasis_val]
  change tangentBasis.equiv modelBasis indexEquiv (tangentBasis i)=modelBasis (indexEquiv i)
  simp only [Module.Basis.equiv_apply]

end Ricci5.Kummer.RealCoordinates
