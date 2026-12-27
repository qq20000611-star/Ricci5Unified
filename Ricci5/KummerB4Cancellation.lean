import Ricci5.KummerB4Linear

/-! # The trace cancellation leaves the rough operator and two commutators -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (H : Quad V ℝ) (x y : V)
def commuted (e u : V) := - H e u x y + (H e x y u - H x e y u) +
    (H e y x u - H y e x u)
def defect (e u : V) :=
  linearSlot H x y e u + linearSlot H y x e u - 2 * commuted H x y e u

def cancelForm : Form V :=
  bundle2 (defect H x y)
    (by simp only [defect,linearSlot,commuted,koszul_apply]; slots)
    (by simp only [defect,linearSlot,commuted,koszul_apply]; slots)
    (by simp only [defect,linearSlot,commuted,koszul_apply]; slots)
    (by simp only [defect,linearSlot,commuted,koszul_apply]; slots)

theorem defect_skew (s : ∀ i j z t, H i j z t = H i j t z) (e u : V) :
    cancelForm H x y e u = -cancelForm H x y u e := by
  simp only [cancelForm,bundle2_apply,defect,linearSlot,commuted,koszul_apply,s]
  ring

theorem cancellation {g : Jet V} {b : Sharp V} (m : g.Metric b) (a : Frame V ι)
    (s : ∀ i j z t, H i j z t = H i j t z) :
    principal a H b x y = ∑ i, commuted H x y (a.e i) (b (a.l i)) := by
  have c := a.flip_trace m (cancelForm H x y)
  simp_rw [defect_skew H x y s (b _)] at c
  simp only [Frame.trace,cancelForm,bundle2_apply,defect,Finset.sum_neg_distrib,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at c
  unfold principal rawLinear
  linear_combination -c/4

end Ricci5.Kummer.Residual
