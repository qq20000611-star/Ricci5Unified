import Ricci5.KummerB2Secant

/-! # Exact second difference equation. No division by a nonzero gap
is needed, so the estimates cover coincident pairs as well. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m} {u v : Ω → Param m → V}

variable {b : Fin m → Ω → Param m → V}

def lower (M : Marking A Ω m) (ν : ℝ) (u : Ω → Param m → V)
    (j : IX) (l : Fin m) (t : U.Edge × ι) (x : X) :=
  ∑ s, before U (da (M.c j s) l) t x * before U (M.term ν u j s) t x

theorem err_eq (M : Marking A Ω m) (ν u j) (t : U.Edge × ι) (x) :
    M.err ν u j t x = (t.1.gap⁻¹)^2 *
      (M.jump ν u j t x - ∑ l, t.1.inc l * M.lower ν u j l t x) := by
  have e : (∑ l, t.1.inc l * M.lower ν u j l t x) =
      ∑ s, tangent U (da (M.c j s)) t x * before U (M.term ν u j s) t x := by
    simp only [lower,tangent,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [e,jump,← Finset.sum_sub_distrib]
  simp only [err,rem,Finset.mul_sum,sub_mul,mul_assoc]

theorem Linearized.change (z : M.Linearized U ν u b) (j l) (e : U.Edge) (i x)
    (hx : x ∈ ball (0:X) A.R) :
    M.W (ν+2) e.w i (M.L e.w e.q (b l e.w e.p)) x j =
      before U (da (M.load ν u j) l) (e,i) x - M.lower ν u j l (e,i) x +
      M.jump ν (b l) j (e,i) x := by
  rw [M.jump_eq _ _ _ e i x hx]
  exact congrArg (· + M.jump ν (b l) j (e,i) x) ((z l j).atPoint e.hp i hx)

theorem residue_algebra {m : ℕ} (d A B J : ℝ) (h f g k : Fin m → ℝ) :
    d^2*(A-(B+J)-(∑ l, h l * (f l-g l+k l))) =
    d^2*(A-B-∑ l, h l * f l) - d^2*(J-∑ l, h l * g l) - ∑ l, d*h l*(d*k l) := by
  have e : (∑ l, d*h l*(d*k l)) = d^2 * ∑ l, h l*k l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem Linearized.residue_load (z : M.Linearized U ν u b) (j) (e : U.Edge) (i x)
    (hx : x ∈ ball (0:X) A.R) :
    M.W (ν+2) e.w i (M.L e.w e.q (residue u b e)) x j =
      rem U (M.load ν u j) (da (M.load ν u j)) (e,i) x - M.err ν u j (e,i) x -
        ∑ l, e.dir l * M.comm ν (b l) j (e,i) x := by
  simp only [residue,map_smul,map_sub,map_sum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,z.change j _ e i x hx,M.comm_eq ν _ j (e,i)]
  rw [M.jump_eq ν u j e i x hx,M.err_eq,rem,tangent]
  exact residue_algebra e.gap⁻¹ (after U (M.load ν u j) (e,i) x)
    (before U (M.load ν u j) (e,i) x) (M.jump ν u j (e,i) x)
    e.inc (fun l => before U (da (M.load ν u j) l) (e,i) x)
    (fun l => M.lower ν u j l (e,i) x) (fun l => M.jump ν (b l) j (e,i) x)

end Marking
end Ricci5.Kummer.AxialGauge
