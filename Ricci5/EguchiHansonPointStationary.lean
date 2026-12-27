import Ricci5.EguchiHansonDifferenceFields
import Ricci5.CapBoundedIncrements

/-! Boundedness of the original solution eliminates its constant increments.
This gives stationarity without any differentiated heat equation. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

namespace PointHeat
variable {σ C : ℝ}

variable {u : PointHeat ha c T}

def Bounded (u : PointHeat ha c T) : Prop :=
  ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖u.val t z x‖≤M

theorem Estimates.constant_time (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.val t z=u.val T z := by
  funext x
  obtain ⟨M,m⟩ := b x
  apply backward_constant (f:=fun r => u.val r z x) (fun s hs => m s hs z) _ ht
  exact fun _ l _ hs => p.time_increment hc l hs z x

theorem Estimates.constant_axial (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (z : ℝ) : u.val T z=u.val T 0 := by
  funext x
  obtain ⟨M,m⟩ := b x
  apply second_constant (f:=fun y => u.val T y x) (m T le_rfl) _ z
  exact fun h y => p.space_increment hc h y x

theorem Estimates.constant_value (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z y : ℝ) : u.val t z=u.val T y := by
  rw [p.constant_time hc b ht z,p.constant_axial hc b z,p.constant_axial hc b y]

theorem Estimates.time_zero (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.time t z=0 := by
  funext x
  have k : HasDerivWithinAt (fun s => u.val s z x) 0 (Iic T) t :=
    (hasDerivAt_const t (u.val T z x)).hasDerivWithinAt.congr_of_mem
      (fun s m => congrFun (p.constant_time hc b m z) x) ht
  have r := uniqueDiffOn_Iic T t ht
  exact ((u.dt t ht z x).derivWithin r).symm.trans (k.derivWithin r)

theorem Estimates.axial_zero (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.axial t z=0 := by
  have h : u.val t = fun _ => u.val T 0 := funext fun y => p.constant_value hc b ht y 0
  funext x
  have k := (u.dz t ht z x).deriv
  rw [h,deriv_const] at k
  exact k.symm

theorem Estimates.axial₂_zero (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.axial₂ t z=0 := by
  have h : u.axial t = fun _ => 0 := funext fun y => p.axial_zero hc b ht y
  funext x
  have k := (u.dzz t ht z x).deriv
  rw [h,deriv_const] at k
  exact k.symm

theorem Estimates.stationary (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) (y : EulerShell) (m : y∈regularBox a) :
    tensorLichnerowicz a (sliceMatrix ha (u.val t z)) (coords y)=0 := by
  rw [(u.slice t ht z).equation y m,p.time_zero hc b ht z,p.axial₂_zero hc b ht z]
  have e : entries 0=0 := by ext i j; simp [entries]
  simp only [sliceMatrix,Pi.zero_apply,smul_zero,sub_zero,adaptedEntries,e,
    Matrix.mul_zero,Matrix.zero_mul]

end PointHeat

end Ricci5.EguchiHanson.Link
