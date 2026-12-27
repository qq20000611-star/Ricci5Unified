import Ricci5.KummerFluidInvariant
import Ricci5.KummerReductionZones

/-! # Dilation and moving-splitting covariance of the Ricci energy -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)
open Pencil (Sheet Stroke Input Positive)
variable {G H : Input C2} {g h : Jet Room} {b : Sharp Room} {s r : ℝ}
    {u w : Stroke} {K : Sheet C2} {p : C2} {x y : Room}

def energy (G : Input C2) (h : Jet Room) :=
  Fluid.norm frame (G.shift.split (G.base+h)) (G.inv h)

theorem realized (m : G.Valid h) : Fluid.energy (Weld.realize G h) = energy G h :=
  (Fluid.pulls (G.shift.pulls m.shear (G.base+h)) (G.shift.coord_metric m.shear m.total)
    (G.shift.split_metric m.shear m.total) frame frame).symm

theorem norm_dilate (g : Jet Room) (b : Sharp Room) (r : ℝ) :
    Fluid.norm frame (g.dilate r) b = r^4 * Fluid.norm frame g b := by
  unfold Fluid.norm
  simp only [dilate_ricci,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem scaled (G : Input C2) (h : Jet Room) (r : ℝ) :
    energy (G.dilate r) (h.dilate r) = r^4 * energy G h := by
  change Fluid.norm frame ((G.shift.dilate r).split (G.base.dilate r + h.dilate r))
    (G.inv h) = _
  rw [← Jet.dilate_add,Shift.dilate_split,norm_dilate]
  rfl

theorem replace (e : G.base = H.base) (d : G.shift = H.shift) (h : Jet Room) :
    energy G h = energy H h := by
  rw [energy,Input.inv,d,e]
  rfl

theorem realizes_dilated (m : G.Valid h) (e : H.base = G.base.dilate r)
    (d : H.shift = G.shift.dilate r) :
    energy H (h.dilate r) = r^4 * Fluid.energy (Weld.realize G h) := by
  rw [realized m,← scaled]
  exact replace (H:=G.dilate r) e d _

end Ricci5.Flux

