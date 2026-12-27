import Ricci5.KummerB4GreenPoint

/-! # Transport of the pairing through any orthonormal resolution of the identity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] {g : Jet V} {b : Sharp V}

namespace Green
variable (a : Frame V ι) (u : Frame V κ) (A B : Form V)

def bilinear (b : Sharp V) :=
  ∑ i, ∑ j, A (a.e i) (a.e j) * B (b (a.l i)) (b (a.l j))

omit [FiniteDimensional ℝ V] in
theorem in_frame (s : Ortho a b) :
    bilinear a A B b = inner a A B := by
  unfold Ortho at s
  simp only [bilinear,s,inner,contract,components]

theorem bilinear_invariant :
    bilinear a A B b = bilinear u A B b := by
  calc
    _ = ∑ i, ∑ j, A (a.e i) (u.e j) * B (b (a.l i)) (b (u.l j)) := by
      exact Finset.sum_congr rfl fun i _ =>
        a.independent u b (show Form V from slot2 x y => A (a.e i) x * B (b (a.l i)) y)
    _ = _ := by
      unfold bilinear
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        a.independent u b (show Form V from slot2 x y => A x (u.e j) * B y (b (u.l j)))

theorem invariant (s : Ortho a b) (t : Ortho u b) : inner a A B = inner u A B := by
  rw [←in_frame a A B s,←in_frame u A B t,bilinear_invariant a u]

omit [FiniteDimensional ℝ V] in
theorem sub_right (h : Form V) :
    inner a A (B-h) = inner a A B - inner a A h := by
  simp only [inner,contract,components,sub_apply,mul_sub,Finset.sum_sub_distrib]
end Green

end Ricci5.Kummer.Residual
