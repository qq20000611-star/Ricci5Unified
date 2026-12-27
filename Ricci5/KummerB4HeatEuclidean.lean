import Ricci5.KummerB4HeatDomain
import Ricci5.KummerB4TensorSource

/-! # The flat Laplacian is the five-direction trace independently of the B4 frame -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V ≃ₗ[ℝ] E}
variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
  {f : Form V} {b : Sharp V}

def euclidean (φ : V ≃ₗ[ℝ] E) : Frame V Ix where
  e i := φ.symm (e i)
  l i := (EuclideanSpace.proj i).comp φ.toContinuousLinearEquiv.toContinuousLinearMap
  expand x := by
    apply φ.injective
    rw [map_sum]
    simp only [map_smul,LinearEquiv.apply_symm_apply]
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,e]
      using! (EuclideanSpace.basisFun Ix ℝ).sum_repr (φ x)

def Euclidean (φ : V ≃ₗ[ℝ] E) (f : Form V) := ∀ x y, f x y = inner ℝ (φ x) (φ y)

theorem Euclidean.dual (p : Euclidean φ f) (d : (Jet.const f).Metric b) (i : Ix) :
    b ((euclidean φ).l i) = φ.symm (e i) := by
  have h : (euclidean φ).l i = f (φ.symm (e i)) := by
    apply ContinuousLinearMap.ext
    intro y
    change φ y i = _
    rw [p,LinearEquiv.apply_symm_apply,e,EuclideanSpace.inner_single_left,map_one,one_mul]
  rw [h]
  exact d.left _

theorem Euclidean.trace (p : Euclidean φ f) (d : (Jet.const f).Metric b)
    (a : Frame V ι) (v : Jet V) :
    (∑ i, v.dd (a.e i) (b (a.l i))) =
      ∑ i, v.dd (φ.symm (e i)) (φ.symm (e i)) := by
  refine (a.independent (euclidean φ) b v.dd).trans ?_
  unfold Frame.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [p.dual d]
  rfl

end FlatCylinder

end Ricci5.Kummer.Residual
