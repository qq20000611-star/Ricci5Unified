import Ricci5.KummerCovariantScalarLinear

/-! # Connection and regularity of the product with a flat real axis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CovariantScalar

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
   {ι : Type*} [Fintype ι] {g F H : X → Form X} {B : X → Sharp X}
   {x y z : X} {f : X → ℝ} {r t : ℝ} {A : Form X} {R : Sharp X} {V : Jet X}
   {a : Frame X ι}

def lift (B : X → Sharp X) (w : Space X) := sharpBlock 1 (B w.2)
variable (m : ∀ x, Regular g B x)
include m

theorem product (w : Space X) :
    (spatial (Relabel.cylinder g) w).Metric (lift B w) := by
  obtain ⟨u,p⟩ := w
  rw [Relabel.cylindrical u (m p).smooth]
  exact Jet.Metric.product 1 (m p).metric one_pos

theorem geometry (w : Space X) : Regular (Relabel.cylinder g) (lift B) w := by
  obtain ⟨u,p⟩ := w
  exact ⟨Relabel.cylinder_smooth _ (m p).smooth, Eventually.of_forall fun x =>
    ⟨(product m x).left,(product m x).right⟩,
    Eventually.of_forall fun x => (product m x).base,(product m (u,p)).positive⟩

theorem connection (w y z : Space X) :
    lc (Relabel.cylinder g) (lift B) w y z = up (lc g B w.2 (v y) (v z)) := by
  obtain ⟨u,x⟩ := w
  change christ (sharpBlock 1 (B x)) (spatial (Relabel.cylinder g) (u,x)).d y z = _
  rw [Relabel.cylindrical _ (m x).smooth,Jet.product_christ]
  rfl

theorem parallel (w y : Space X) :
    lc (Relabel.cylinder g) (lift B) w y axis = 0 := by
  rw [connection m,v_axis,map_zero,map_zero]

theorem axial_rough (a : Frame X ι) (w : Space X)
    (k : ∀ y z, ricci a (spatial g w.2) (B w.2) y z = 0)
    (W : Jet (Space X)) (y : Space X) :
    lich a.axial (spatial (Relabel.cylinder g) w) (lift B w) W axis y =
      rough a.axial (spatial (Relabel.cylinder g) w) (lift B w) W axis y := by
  obtain ⟨t,x⟩ := w
  rw [Relabel.cylindrical _ (m x).smooth]
  simp only [lift,lich,product_rm,product_ricci,k,v_axis]
  simp [rmAct,riem,curve_apply]

end Ricci5.CovariantScalar
