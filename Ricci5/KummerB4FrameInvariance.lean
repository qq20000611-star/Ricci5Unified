import Ricci5.KummerB4Lichnerowicz

/-! # Intrinsic vertical Lichnerowicz Laplacian and orthonormal testing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] {g : Jet V} {b : Sharp V}

namespace Green
variable (a : Frame V ι) (u : Frame V κ)

theorem lap_same (h : Jet V) (x y : V) :
    rough a g b h x y = rough u g b h x y := by
  exact a.independent u b
    (show Form V from slot2 p q => hess (christ b g.d) (dc b g) h p q x y)

theorem curvature_same (h : Jet V) (x y : V) :
    rmAct a g b h x y = rmAct u g b h x y := by
  exact a.independent u b (show Form V from slot2 p q => h.val (riem g b x y p) q)

theorem ric_same (x y : V) : ricci a g b x y = ricci u g b x y :=
  a.tr_independent u _

theorem lich_same (h : Jet V) (x y : V) :
    lich a g b h x y = lich u g b h x y := by
  simp only [lich,lap_same a u,curvature_same a u,ric_same a u]

def Ortho (b : Sharp V) := ∀ i, b (a.l i) = a.e i

def contract (A B : V → V → ℝ) := ∑ i, ∑ j, A (a.e i) (a.e j)*B (a.e i) (a.e j)

omit [FiniteDimensional ℝ V] in
theorem contract_comm (A B : V → V → ℝ) :
    contract a A B = contract a B A := by simp only [contract,mul_comm]

omit [FiniteDimensional ℝ V] in
theorem transpose {B : V → V → ℝ} (s : ∀ x y, B x y = B y x) (A : V → V → ℝ) :
    contract a (fun x y => A y x) B = contract a A B := by
  unfold contract
  rw [Finset.sum_comm]
  simp only [s]
end Green

end Ricci5.Kummer.Residual
