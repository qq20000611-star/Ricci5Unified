import Ricci5.KummerFrameChristoffel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scalar contraction of the first pair of indices commutes with
pullback. The remaining, covariant index still has its transpose. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}

theorem blocks (f : I → I → I → I → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := rotate (fun i j a => ∑ b, f i j a b)
    _ = _ := Finset.sum_congr rfl fun a _ => rotate (fun i j b => f i j a b)

theorem contract_two (C H : Square) (T : I → I → ℝ) :
    ∑ i, ∑ j, H i j * two C T i j = ∑ a, ∑ b, (C*H*Cᵀ) a b * T a b := by
  have he (a b : I) : (C*H*Cᵀ) a b = two Cᵀ H a b := by
    simpa only [Matrix.transpose_transpose] using! matrix_at Cᵀ H a b
  simp only [he,two,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [blocks]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem contract_three (hC : IsUnit C.det) (M : Square) (T : Triple) (k : I) :
    ∑ i, ∑ j, (Cᵀ*M*C)⁻¹ i j * three C T i j k =
      one C (fun d => ∑ a, ∑ b, M⁻¹ a b * T a b d) k := by
  let H := (Cᵀ*M*C)⁻¹
  have e (i j : I) : three C T i j k =
      ∑ d, C d k * two C (fun a b => T a b d) i j := by
    simp only [three,two,Finset.mul_sum]
    rw [rotate]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have z (d : I) : ∑ i, ∑ j, H i j * two C (fun a b => T a b d) i j =
      ∑ a, ∑ b, M⁻¹ a b * T a b d := by
    rw [contract_two,show C*H*Cᵀ=M⁻¹ from inverse hC M]
  simp only [e,one,← z,Finset.mul_sum]
  rw [rotate]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by dsimp only [H]; ring

end Ricci5.Kummer.Schauder.SecondOrder.Frame
