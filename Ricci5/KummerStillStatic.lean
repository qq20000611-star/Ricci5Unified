import Ricci5.KummerRelabelProduct
import Ricci5.KummerStillStop

/-! # The stationary reference residual of a Ricci-flat transverse metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}

theorem free_zero_speed (k : u.speed = 0) (H : Sheet X) (x : X)
    (a : Frame (Space X) ι) (y z : Space X) :
    (H.input u x).free a y z = 2 * ricci a ((H.shear u x).split (H.back u x))
      (H.input u x).ref y z := by
  change (H.shear u x).operator a 1 (H.back u x) (H.input u x).ref
    (H.back u x) (H.input u x).ref (H.dt u x) (H.twist u x)
      (H.advect u x) (H.slope u x) 0 0 y z = _
  have m := silent H x k
  simp [Shift.operator,Shift.evolution,m.1,m.2.1,m.2.2,modified_self,lie,Sheet.dt,
    ticks,k,Prod.mk_zero_zero,Shift.insert_apply,Shift.transportRate]

theorem cylinder (H : Sheet X) (b : Spin) :
    H.ambient (stop b) = Relabel.cylinder (fun x => H.metric (b,x)) := by
  funext p
  rw [Sheet.ambient,along,curve]
  rfl

theorem free (H : Sheet X) (b : Spin) (x : X) (a : Frame X ι)
    {s : Sharp X} (m : ContDiffAt ℝ 2 (fun y => H.metric (b,y)) x)
    (g : (spatial (fun y => H.metric (b,y)) x).Metric s)
    (k : ∀ y z, ricci a (spatial (fun y => H.metric (b,y)) x) s y z = 0)
    (y z : Space X) : (H.input (stop b) x).free a.axial y z = 0 := by
  have d := g.product (k:=1) one_pos
  have v : (H.input (stop b) x).ref = sharpBlock 1 s := by
    change (H.back (stop b) x).val.inverse = _
    rw [Sheet.back,cylinder,Relabel.cylindrical _ m]
    exact DualAt.inverse ⟨d.left,d.right⟩
  rw [free_zero_speed rfl,shear,Shift.zero_split,v,Sheet.back,cylinder,Relabel.cylindrical _ m,
    product_ricci,k,mul_zero]

end Ricci5.Still
