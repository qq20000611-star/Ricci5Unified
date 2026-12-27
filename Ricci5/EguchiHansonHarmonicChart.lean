import Ricci5.EguchiHansonRealRates
import Ricci5.EguchiHansonRealInverse
import Ricci5.FibreCometricHessian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The affine coordinates are harmonic. Contracting the Christoffel
symbols against the true inverse Gram matrix gives zero even at k=0. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

open LocalMetric.ShiftedSlice.Bochner

def inPlane (u : C2) (F : Fin 4 → Fin 4 → ℝ) :=
  quad (coord u) F + quad (coord (Complex.I • u)) F

theorem trace_planes (ha : 0<a) (p : C2) (F : Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, (gram a (coord p))⁻¹ i j*F i j) =
      horWeight a p * inPlane (horizontal p) F + vertWeight a p * inPlane alongFibre F := by
  simp only [inverse_gram ha,cometric,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,plane,
    proj,Matrix.vecMulVec_apply,inPlane,quad,add_mul,mul_add,Finset.mul_sum,
    Finset.sum_add_distrib,mul_assoc]

theorem trace_lower (ha : 0<a) (p : C2) (l : Fin 4) :
    (∑ i, ∑ j, (gram a (coord p))⁻¹ i j * firstKind (gram a) (coord p) l i j)=0 := by
  rw [trace_planes ha p (firstKind (gram a) (coord p) l)]
  simp only [inPlane,first_pair ha,mul_zero,add_zero]

theorem sum_last (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  have e (i : Fin 4) : (∑ j, ∑ k, f i j k) = ∑ k, ∑ j, f i j k := Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]

theorem trace_gamma (ha : 0<a) (p : C2) (k : Fin 4) :
    (∑ i, ∑ j, (gram a (coord p))⁻¹ i j * Γ (gram a) (coord p) k i j)=0 := by
  let G := (gram a (coord p))⁻¹
  have e (i j : Fin 4) : Γ (gram a) (coord p) k i j =
      ∑ l, G k l * firstKind (gram a) (coord p) l i j :=
    congrFun (gamma_vec _ _ i j) k
  simp only [e,Finset.mul_sum]
  rw [sum_last]
  apply Finset.sum_eq_zero
  intro l _
  calc
    _ = G k l * (∑ i, ∑ j, G i j * firstKind (gram a) (coord p) l i j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by unfold G; rw [trace_lower ha,mul_zero]

theorem lap_reduction (ha : 0<a) (p : C2) (f : R → ℝ) :
    scalarLap (gram a) f (coord p) =
      ∑ i, ∑ j, (gram a (coord p))⁻¹ i j * D (D f j) i (coord p) := by
  simp only [scalarLap,covHess,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  apply sub_eq_self.mpr
  rw [sum_last]
  apply Finset.sum_eq_zero
  intro k _
  simp only [← mul_assoc,← Finset.sum_mul,trace_gamma ha,zero_mul]

end Ricci5.Kummer.EHMaximum.RealChart
