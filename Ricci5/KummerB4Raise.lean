import Ricci5.KummerB4Order

/-! # A fixed-frame contraction formula for the true tester -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ]
open Green

def raiseBoth (a : Frame X ι) : Bi (Sharp X) (Form (Form X)) :=
  ∑ i, ∑ j, (slot b => slot c => slot z => slot h =>
    h (a.e i) (a.e j) * z (b (a.l i)) (c (a.l j)))

variable (a : Frame X ι) (u : Frame X κ) (b : Sharp X) (z h : Form X)

theorem raise_eq :
    raiseBoth a b b z h =
      ∑ i, ∑ j, h (a.e i) (a.e j)*z (b (a.l i)) (b (a.l j)) := by
  simp only [raiseBoth,sum_apply,bundle_apply]

omit [FiniteDimensional ℝ X] in
theorem one_index (f g : Dual X) :
    ∑ i, f (a.e i) * g (b (a.l i)) = ∑ i, f (u.e i) * g (b (u.l i)) :=
  a.independent u b (f.smulRight g)

theorem raise_ortho (v : Ortho u b) : raiseBoth a b b z h = inner u h z := by
  rw [raise_eq]
  calc
    _ = ∑ i, ∑ j, h (a.e i) (u.e j)*z (b (a.l i)) (b (u.l j)) :=
      Finset.sum_congr rfl fun i _ => one_index a u b (h (a.e i)) (z (b (a.l i)))
    _ = ∑ i, ∑ j, h (u.e i) (u.e j)*z (b (u.l i)) (b (u.l j)) := by
      rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j =>
        h (u.e i) (u.e j)*z (b (u.l i)) (b (u.l j)))]
      exact Finset.sum_congr rfl fun i _ =>
        one_index a u b (h.flip (u.e i)) (z.flip (b (u.l i)))
    _ = inner u h z := by unfold Ortho at v; simp only [Green.inner,contract,components,v]
end Testing

end Ricci5.Kummer.Residual
