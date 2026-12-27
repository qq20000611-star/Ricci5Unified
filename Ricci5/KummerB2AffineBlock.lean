import Ricci5.KummerB2Block

/-! # Differential of the total moving chart and the shifted product -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Axis

def movingPush (L : Mx) (d : X) (v : Space5) : Space5 :=
  Fin.cons (v 0) (L *ᵥ tailCov v + (v 0) • d)

theorem moving_cons (L : Mx) (d : X) (t : ℝ) (v : X) :
    movingPush L d (Fin.cons t v) = Fin.cons t (L *ᵥ v + t • d) := rfl

theorem moving_tilt {L : Mx} {b b' d : X} (e : L *ᵥ b = b' + d) (v : Space5) :
    tilt b' (movingPush L d v) = L *ᵥ tilt b v := by
  rw [tilt_eq,tilt_eq,Matrix.mulVec_add,Matrix.mulVec_smul,e,smul_add]
  change L *ᵥ tailCov v + (v 0) • d + (v 0) • b' = _
  abel

theorem moving_pull {G H L : Mx} {b b' d : X} (g : G.PosDef) (h : H.PosDef)
    (m : G = Lᵀ * H * L) (e : L *ᵥ b = b' + d) (v w : Space5) :
    v ⬝ᵥ (assemble G b 1 *ᵥ w) =
      movingPush L d v ⬝ᵥ (assemble H b' 1 *ᵥ movingPush L d w) := by
  have a (S : Mx) (c : X) (r : S.PosDef) (v w : Space5) :
      v ⬝ᵥ (assemble S c 1 *ᵥ w) =
        v 0 * w 0 + tilt c v ⬝ᵥ (S *ᵥ tilt c w) := by
    rw [dotProduct,Fin.sum_univ_succ,assemble_time r]
    simp only [assemble_times,one_pow,one_mul,dotProduct,tilt,add_mul,mul_add,
      Finset.mul_sum,Finset.sum_add_distrib,mul_comm (c _),mul_assoc]
    ring
  rw [a G b g,a H b' h,moving_tilt e,moving_tilt e,m,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  rfl

end Axis
end Ricci5.Kummer.AxialGauge
