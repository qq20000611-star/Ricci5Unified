import Ricci5.KummerB4Regular

/-! # Contractions of two lowered connection symbols in any resolution of the identity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

def tensor (a : Frame V ι) (b : Sharp V) (P Q : Form V) :=
  ∑ i, P (a.e i) (b (Q (b (a.l i))))

omit [FiniteDimensional ℝ V] in
theorem dual_sum (l p : Dual V) (b : Sharp V) :
    (∑ i, l (a.e i) * p (b (a.l i))) = p (b l) := by
  conv_rhs => rw [←expand_dual a l]
  simp only [map_sum,map_smul,smul_eq_mul]

include m
omit [FiniteDimensional ℝ V] in
theorem two_forms (P Q : Form V) : tensor a b P Q =
    ∑ i, ∑ j, P (a.e i) (a.e j) * Q (b (a.l i)) (b (a.l j)) := by
  unfold tensor
  simp_rw [dual_sum a]
  exact Finset.sum_congr rfl (fun _ _ => m.dual _ _)

theorem tensor_symm (P Q : Form V) : tensor a b P Q = tensor a b Q P := by
  have h := a.flip_trace m (bundle2 (fun z u => Q z (b (P u))) (by slots) (by slots)
    (by slots) (by slots))
  simp only [bundle2_apply,Frame.trace] at h
  exact (Finset.sum_congr rfl (fun _ _ => m.dual _ _)).trans h

omit [FiniteDimensional ℝ V] in
theorem tensor_flip (P Q : Form V) (s : ∀ x y, Q x y = Q y x) :
    tensor a b P.flip Q = tensor a b P Q := by
  rw [two_forms a m,two_forms a m,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (s _ _)

end Ricci5.Balance
