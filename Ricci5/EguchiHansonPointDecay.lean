import Ricci5.CapDifferenceBounds
import Ricci5.EguchiHansonPointHeat
import Ricci5.EguchiHansonPowerHeat

/-! For a field and its time and second axial derivatives with square
integrable power decay, the first axial bound follows by interpolation. -/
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

variable {A D : ℝ}

def Decay (a T σ C : ℝ) (f : Profile OpenChart Columns) : Prop :=
  ∀ t≤T, ∀ z x, ‖f t z x‖≤envelope a σ C x

theorem decay_sub {f g : Profile OpenChart Columns}
    (p : Decay a T σ C f) (q : Decay a T σ C g) :
    Decay a T σ (2*C) (fun t z x => f t z x-g t z x) := by
  intro t ht z x
  apply ((norm_sub_le _ _).trans (add_le_add (p t ht z x) (q t ht z x))).trans
  unfold envelope
  exact le_of_eq (by ring)

theorem decay_axial (u : PointHeat ha c T) (p : Decay a T σ A u.val)
    (q : Decay a T σ D u.axial₂) : Decay a T σ (2*A+D) u.axial := by
  intro t ht z x
  have e := axial_first_bound (f:=fun y => u.val t y x) (g:=fun y => u.axial t y x)
    (k:=fun y => u.axial₂ t y x) (fun y => u.dz t ht y x)
    (fun y => u.dzz t ht y x) (fun y => p t ht y x) (fun y => q t ht y x) z
  apply e.trans
  unfold envelope
  exact le_of_eq (by ring)

def power (u : PointHeat ha c T) (hσ : 0<σ) (hA : 0≤A) (hC : 0≤C) (hD : 0≤D)
    (v : Decay a T σ A u.val) (p : Decay a T σ C u.time) (q : Decay a T σ D u.axial₂) :
    PowerHeat ha c T where
  W := ⟨u.val,σ,A,hσ,hA,u.con,v⟩
  time := ⟨u.time,σ,C,hσ,hC,u.ct,p⟩
  axial := ⟨u.axial,σ,2*A+D,hσ,by positivity,u.cz,u.decay_axial v q⟩
  axial₂ := ⟨u.axial₂,σ,D,hσ,hD,u.czz,q⟩
  dt := u.dt
  dz := u.dz
  dzz := u.dzz
  slice := u.slice

end PointHeat

end Ricci5.EguchiHanson.Link
