import Ricci5.KummerA3Point
import Ricci5.KummerA3Power
import Ricci5.CapDifferenceBounds

/-! # Square-integrable first axial derivative by interpolation -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace N]
variable {a : End N} {T t c : ℝ}
variable {M : Operator a E}

namespace PointHeat
variable {σ C : ℝ}

variable {A D : ℝ}

def Decay (a : End N) (T σ C : ℝ) (f : Profile N E) : Prop :=
  ∀ t≤T, ∀ z x, ‖f t z x‖≤envelope a σ C x

omit [InnerProductSpace ℝ E] [MetricSpace N] in
theorem decay_sub {f g : Profile N E}
    (p : Decay a T σ C f) (q : Decay a T σ C g) :
    Decay a T σ (2*C) (fun t z x => f t z x-g t z x) := by
  intro t ht z x
  apply ((norm_sub_le _ _).trans (add_le_add (p t ht z x) (q t ht z x))).trans
  unfold envelope
  exact le_of_eq (by ring)

theorem decay_axial (u : PointHeat M c T) (p : Decay a T σ A u.val)
    (q : Decay a T σ D u.axial₂) : Decay a T σ (2*A+D) u.axial := by
  intro t ht z x
  have e := axial_first_bound (f:=fun y => u.val t y x) (g:=fun y => u.axial t y x)
    (k:=fun y => u.axial₂ t y x) (fun y => u.dz t ht y x)
    (fun y => u.dzz t ht y x) (fun y => p t ht y x) (fun y => q t ht y x) z
  apply e.trans
  unfold envelope
  exact le_of_eq (by ring)

def power (u : PointHeat M c T) (hσ : 0<σ) (hA : 0≤A) (hC : 0≤C) (hD : 0≤D)
    (v : Decay a T σ A u.val) (p : Decay a T σ C u.time) (q : Decay a T σ D u.axial₂) :
    PowerHeat M c T where
  W := ⟨u.val,σ,A,hσ,hA,u.con,v⟩
  time := ⟨u.time,σ,C,hσ,hC,u.ct,p⟩
  axial := ⟨u.axial,σ,2*A+D,hσ,by positivity,u.cz,u.decay_axial v q⟩
  axial₂ := ⟨u.axial₂,σ,D,hσ,hD,u.czz,q⟩
  dt := u.dt
  dz := u.dz
  dzz := u.dzz
  slice := u.slice

end PointHeat

end Core
end Ricci5.Kummer.MovingCap
