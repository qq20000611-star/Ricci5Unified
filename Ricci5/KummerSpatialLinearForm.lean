import Ricci5.KummerSpatialMode

/-! # The principal term is bilinear in the two test vectors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {G H : X → Form X} {B : X → Sharp X} {p : X}

variable {I : Type*} [Fintype I]

def part (H : Quad X ℝ) (e u : X) : Form X :=
  bundle2 (fun x y => linearSlot H x y e u)
    (by intros; simp only [linearSlot,koszul_apply,map_add,add_apply]; ring)
    (by intros; simp only [linearSlot,koszul_apply,map_smul,smul_apply,smul_eq_mul]; ring)
    (by intros; simp only [linearSlot,koszul_apply,map_add,add_apply]; ring)
    (by intros; simp only [linearSlot,koszul_apply,map_smul,smul_apply,smul_eq_mul]; ring)

def lead (f : Frame X I) (H : Quad X ℝ) (r : Sharp X) : Form X :=
  ∑ i, part H (f.e i) (r (f.l i))

theorem lead_apply (f : Frame X I) (H : Quad X ℝ) (r : Sharp X) (x y : X) :
    lead f H r x y = rawLinear f H r x y := by
  simp only [lead,_root_.sum_apply,part,bundle2_apply,rawLinear]

def operator (f : Frame X I) (H : Quad X ℝ) (r : Sharp X) : Form X :=
  (2:ℝ)⁻¹ • (lead f H r + (lead f H r).flip)

theorem operator_apply (f : Frame X I) (H : Quad X ℝ) (r : Sharp X) (x y : X) :
    operator f H r x y = principal f H r x y := by
  simp only [operator,smul_apply,add_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,
    lead_apply,Kummer.Residual.principal]
  ring

end Ricci5.Spatial
