import Ricci5.KummerB2Polynomial
import Ricci5.FibreCovector

/-! # Normal coordinates from the metric and its Christoffel symbols -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

structure Normal (g : X → Mx) (x : X) : Prop where
  reg : RegularAt g x
  orth : g x = 1
  zero : ∀ i j k, Γ g x i j k = 0

structure NormalChart (g : X → Mx) (q : X) (F : X → X) : Prop where
  center : F 0 = q
  smooth : ∀ᶠ y in 𝓝 (0:X), ContDiffAt ℝ ∞ F y
  unit : IsUnit (jac F 0).det
  normal : Normal (pb F g) 0

def normalCoef (g : X → Mx) (q : X) (A : Mx) : Coef₂ :=
  fun i j k => -∑ l, (∑ m, A m k * Γ g q i m l) * A l j

theorem normalCoef_symm (r : RegularAt g q) (A : Mx) (i j k) :
    normalCoef g q A i j k = normalCoef g q A i k j := by
  simp only [normalCoef,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by
    rw [fibre_symbol_symm r i m l]
    ring

open Schauder.SecondOrder (exists_frame frame_identity)
variable [shape : FlatShape]

theorem exists_normal (r : RegularAt g q) : ∃ F, NormalChart g q F := by
  obtain ⟨P,b,e⟩ := exists_frame r.at_point
  let A := P⁻¹
  let B := normalCoef g q A
  let f := polynomial q A B
  have h := normalCoef_symm r A
  have c : f 0 = q := polynomial_zero q A B
  have j : jac f 0 = A := jac_zero q A B h
  have u : IsUnit (jac f 0).det := by
    rw [j,show A=P⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact b.inv
  have d : ContDiffAt ℝ ∞ f 0 := (polynomial_smooth q A B).contDiffAt
  have C := change (x:=0) (g:=g) (d.of_le (by simp)) u (c.symm ▸ r)
  refine ⟨f,c,Eventually.of_forall fun _ => (polynomial_smooth q A B).contDiffAt,u,C.source,?_,?_⟩
  · rw [pb,j,c]
    exact frame_identity b e
  intro i k l
  have t : frameDerivative f g k 0 = 0 := by
    ext a m
    rw [frameDerivative,Matrix.add_apply,Matrix.mul_apply]
    have z : matD (jac f) k 0 a m = B a m k := jac_second q A B h _ _ _ _
    simp only [z,pulledConnection,along_apply,j,c,connectionMatrix,B,normalCoef,
      neg_add_cancel,Matrix.zero_apply]
  have eq := congrArg ((jac f 0)⁻¹ * ·) ((C.connection k).trans t)
  rw [← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul,mul_zero] at eq
  exact congrFun (congrFun eq i) l

end Local
end Ricci5.Kummer.AxialGauge
