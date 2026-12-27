import Ricci5.KummerFluidEnergy
import Ricci5.KummerB4RicciForm
import Ricci5.KummerB4FrameInvariance

/-! # Frame independence and covariance of the Ricci energy -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)
variable {G H : Jet Room} {B D : Sharp Room} {a c : Frame Room Ix} {t : Change Room}

theorem pair (a c : Frame Room Ix) (B : Sharp Room) (u v : Dual Room) :
    ∑ i, u (B (a.l i)) * v (a.e i) = ∑ i, u (B (c.l i)) * v (c.e i) :=
  a.independent c B (show Form Room from slot2 x y => u y * v x)

theorem table (a c : Frame Room Ix) (B : Sharp Room) (F : Form Room) :
    ∑ i, ∑ j, F (B (a.l i)) (B (a.l j)) * F (a.e i) (a.e j) =
      ∑ i, ∑ j, F (B (c.l i)) (B (c.l j)) * F (c.e i) (c.e j) := by
  have h (i : Ix) := pair a c B (F (B (a.l i))) (F (a.e i))
  simp_rw [h]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => pair a c B (F.flip (B (c.l j))) (F.flip (c.e j))

theorem independent (a c : Frame Room Ix) (G : Jet Room) (B : Sharp Room) :
    norm a G B = norm c G B := by
  unfold norm
  simp only [Green.ric_same a c]
  exact table a c B (ricciForm c G B)

theorem pulls (d : t.Pulls G H) (m : G.Metric B) (n : H.Metric D)
    (a c : Frame Room Ix) : norm a H D = norm c G B := by
  rw [independent c (t.moved a)]
  unfold norm
  simp only [d.ricci m n,d.inverse m n,Green.ric_same (t.moved a) a]
  rfl

end Ricci5.Fluid
