import Ricci5.EguchiHansonPointStationary
import Ricci5.EguchiHansonPowerObservation

/-! Recover the earlier derivative interface as a consequence of
stationarity. The zero fields are the actual derivatives on the past. -/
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

def nullField (a T : ℝ) : PowerField a T where
  val _ _ _ := 0
  σ := 1
  C := 0
  exponent := one_pos
  constant := le_rfl
  continuous _ _ _ := continuous_const
  decay _ _ _ _ := by simp [envelope]

def nullHeat (ha : 0<a) (c T : ℝ) : PowerHeat ha c T where
  W := nullField a T
  time := nullField a T
  axial := nullField a T
  axial₂ := nullField a T
  dt t _ _ _ := (hasDerivAt_const t (0 : Columns)).hasDerivWithinAt
  dz _ _ z _ := hasDerivAt_const z (0 : Columns)
  dzz _ _ z _ := hasDerivAt_const z (0 : Columns)
  slice _ _ _ := by
    change HeatSlice ha c (fun _ => 0) (fun _ => 0) (fun _ => 0)
    have e : entries 0=0 := by ext i j; simp [entries]
    have k : sliceMatrix ha (fun _ => 0)=0 := by
      funext x
      simp [sliceMatrix,adaptedEntries,e]
    constructor
    · rw [k]
      exact NormalTensor.nil a
    · intro y _
      simp [k]
    · intro y _
      simp [k]
    · intro y _
      rw [k,lich_nil]
      simp [k]

def nullPair (ha : 0<a) (c T : ℝ) : PowerPair ha c T :=
  ⟨nullHeat ha c T,nullHeat ha c T,fun _ _ _ => rfl⟩

def Estimates.derived (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded) :
    PowerAncient ha c T u.val where
  t₁ := nullPair ha c T
  t₂ := nullPair ha c T
  z₂ := nullPair ha c T
  uz := u.axial T
  evolution _ _ _ := rfl
  time t ht z x := by
    have h := u.dt t ht z x
    rw [p.time_zero hc b ht z] at h
    exact h
  first z x := u.dz T le_rfl z x
  second z x := by
    have h := u.dzz T le_rfl z x
    rw [p.axial₂_zero hc b le_rfl z] at h
    exact h

def Estimates.derivedSlice (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded) (z : ℝ) :
    HeatSlice ha c (u.val T z) ((p.derived hc b).t₁.W.W.val T z)
      ((p.derived hc b).z₂.W.W.val T z) := by
  have s := u.slice T le_rfl z
  rw [p.time_zero hc b le_rfl z,p.axial₂_zero hc b le_rfl z] at s
  exact s

end PointHeat

end Ricci5.EguchiHanson.Link
