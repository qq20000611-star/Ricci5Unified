import Ricci5.KummerB3Material

/-! # The residual in B3 is the restriction of the coordinate flow operator -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

open Ricci5.LocalMetric.OrthogonalSlice (lieMetric)

/-- The input to the coordinate comparison at one point, in a chart
transported by the background axial direction. W is (d₀+y)ν₀+Y. -/
structure Realizes (u : Point) where
  F : ℝ → MetricField
  G : ℝ → MetricField
  χ : Space5 → Space5
  W : Space5 → Space5
  z : ℝ
  p : CoordinateSpace 4
  regular : RegularAt (G 0) (insertSlice z p)
  model : Reads u.m (F 0) (insertSlice z p)
  jets : Jets (F 0) (G 0) (insertSlice z p) u.h
  flat : ∀ i j, fibreRicci (induced (F 0) z) p i j = 0
  drift : DriftSlots u.a (F 0) W (insertSlice z p)
  smooth : C1 W (insertSlice z p)
  time : TimeSlots F G χ (insertSlice z p) u

namespace Realizes
variable {u : Point} (a : Realizes u)

def atSite := insertSlice a.z a.p
def total := a.χ + V (a.F 0) (a.G 0) + a.W

/-- The actual time derivative, coordinate Ricci tensor and Lie derivative. -/
def flow (i j : D) :=
  speed a.G a.atSite i j + 2*ricci (a.G 0) a.atSite i j -
    lieMetric (a.G 0) a.total a.atSite i j

def horizontal : Mat := .of fun i j => a.flow i.succ j.succ

theorem inverse : (a.G 0 a.atSite)⁻¹ = u.d := by
  have r : u.d * a.G 0 a.atSite = 1 := by
    rw [atSite,metric_sum a.model a.jets]
    exact u.inverse
  exact (left_inv_eq_right_inv r (right_inv a.regular)).symm

theorem drift_sum (i j : D) :
    lieMetric (a.G 0) a.total a.atSite i j =
      lieMetric (a.G 0) a.χ a.atSite i j +
      lieMetric (a.G 0) (V (a.F 0) (a.G 0)) a.atSite i j +
      lieMetric (a.G 0) a.W a.atSite i j := by
  have v := V_diff a.model.block.regular a.regular
  have t := a.time.regular
  unfold total atSite
  rw [lie_add (W := a.χ + V (a.F 0) (a.G 0)) (fun k => (t k).add (v k)) a.smooth,
    lie_add (Y := V (a.F 0) (a.G 0)) t v]

theorem horizontal_eq : a.horizontal = .of u.residual := by
  ext i j
  have r := modified_eq a.model.block.regular a.regular i.succ j.succ
  rw [a.jets.covariant_once a.model, a.jets.covariant_twice a.model a.regular,
    a.model.ricci a.flat,show (a.G 0 (insertSlice a.z a.p))⁻¹ = u.d from a.inverse] at r
  unfold modified at r
  rw [horizontal,of_apply,flow,a.drift_sum,atSite,of_apply,Point.residual,
    lie_drift a.model a.jets a.regular a.drift]
  linarith only [r,a.time.sum a.model.block.regular a.regular i j]

end Realizes

end Ricci5.Kummer.Projection.Tensor.Coordinate
