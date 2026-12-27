import Ricci5.KummerA1Projection

/-! # Normalization of a uniformly spacelike column -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}
variable {s : Finset ι} {j l : ι} {v w : VF ι}


def normalized (G : MF ι) (v : VF ι) : VF ι :=
  fun i => (root (measurePair G v v))⁻¹ * v i

theorem reg_normalized [OpenD D] (g : RM D a k G)
    (f : ∀ i, Reg D a k (v i)) (p : Positive D (measurePair G v v)) (i : ι) :
    Reg D a k (normalized G v i) :=
  (((g.pair f f).sqrt p).inv p.sqrt.away).mul (f i)

theorem normalized_eq (G : MF ι) (v : VF ι) (z : Y) :
    vector (normalized G v) z = (Real.sqrt (form (mat G z) (vector v z) (vector v z)))⁻¹ •
      vector v z := rfl

theorem normalized_unit (p : Positive D (measurePair G v v)) (e : z ∈ D) :
    form (mat G z) (vector (normalized G v) z) (vector (normalized G v) z) = 1 := by
  have d : 0 < form (mat G z) (vector v z) (vector v z) := p.pos e
  rw [normalized_eq,form,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,inv_pow,Real.sq_sqrt d.le]
  exact inv_mul_cancel₀ d.ne'

theorem normalized_orth (e : form (mat G z) (vector w z) (vector v z) = 0) :
    form (mat G z) (vector w z) (vector (normalized G v) z) = 0 := by
  rw [normalized_eq,form,Matrix.mulVec_smul,dotProduct_smul]
  rw [form] at e
  rw [e,smul_zero]

end Ricci5.Kummer.AxisChart
