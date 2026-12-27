import Ricci5.KummerB2Transport

/-! # The action of a fixed fibre map on the shifted product -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Axis
variable {m : ℕ}

def push (L : Mx) (v : Space5) : Space5 := Fin.cons (v 0) (L *ᵥ tailCov v)
def gauge (V : GaugeFamily 4 m) (P : Param 2 → Param m) (u : Param 2) (x : X) :=
  axialGauge V P (u 1) (insertSlice (u 0) x)

theorem gauge_eq (V : GaugeFamily 4 m) (P : Param 2 → Param m) (u : Param 2) (x : X) :
    gauge V P u x = Fin.cons 0 (pathLift V P u 1 x) := by
  rw [gauge,axialGauge,spatial_insert]
  rfl

theorem tilt_eq (b : X) (v : Space5) : tilt b v = tailCov v + (v 0) • b := by
  funext i
  simp [tilt,tailCov,mul_comm]

theorem push_tilt (L : Mx) (b : X) (v : Space5) :
    tilt (L *ᵥ b) (push L v) = L *ᵥ tilt b v := by
  rw [tilt_eq,tilt_eq,Matrix.mulVec_add,Matrix.mulVec_smul]
  rfl

theorem block_pull {G H L : Mx} {b d : X} (g : G.PosDef) (h : H.PosDef)
    (m : G = Lᵀ * H * L) (e : L *ᵥ b = d) (v w : Space5) :
    v ⬝ᵥ (assemble G b 1 *ᵥ w) =
      push L v ⬝ᵥ (assemble H d 1 *ᵥ push L w) := by
  have a (S : Mx) (c : X) (r : S.PosDef) (v w : Space5) :
      v ⬝ᵥ (assemble S c 1 *ᵥ w) =
        v 0 * w 0 + tilt c v ⬝ᵥ (S *ᵥ tilt c w) := by
    rw [dotProduct,Fin.sum_univ_succ,assemble_time r]
    simp only [assemble_times,one_pow,one_mul,dotProduct,tilt,add_mul,mul_add,
      Finset.mul_sum,Finset.sum_add_distrib,mul_comm (c _),mul_assoc]
    ring
  rw [a G b g,a H d h,← e,push_tilt,push_tilt,m,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  rfl

theorem push_cons (L : Mx) (t : ℝ) (v : X) :
    push L (Fin.cons t v) = Fin.cons t (L *ᵥ v) := rfl

end Axis
end Ricci5.Kummer.AxialGauge
