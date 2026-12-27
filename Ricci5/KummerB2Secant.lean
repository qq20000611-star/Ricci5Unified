import Ricci5.KummerB2Variation

/-! # The difference equation in the second endpoint chart -/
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

def quot (u : Ω → Param m → V) (e : U.Edge) :=
  e.gap⁻¹ • (u e.w e.q - u e.w e.p)
def residue (u : Ω → Param m → V) (b : Fin m → Ω → Param m → V) (e : U.Edge) :=
  (e.gap⁻¹)^2 • (u e.w e.q - u e.w e.p - ∑ l, e.inc l • b l e.w e.p)
def jump (M : Marking A Ω m) (ν : ℝ) (u : Ω → Param m → V) (j : IX)
    (t : U.Edge × ι) (x : X) :=
  ∑ s, (after U (M.c j s) t x - before U (M.c j s) t x) * before U (M.term ν u j s) t x
def comm (M : Marking A Ω m) (ν : ℝ) (u : Ω → Param m → V) (j : IX)
    (t : U.Edge × ι) (x : X) :=
  ∑ s, slope U (M.c j s) t x * before U (M.term ν u j s) t x
def err (M : Marking A Ω m) (ν : ℝ) (u : Ω → Param m → V) (j : IX)
    (t : U.Edge × ι) (x : X) :=
  ∑ s, rem U (M.c j s) (da (M.c j s)) t x * before U (M.term ν u j s) t x

variable (M ν u)
theorem jump_eq (j) (e : U.Edge) (i x) (hx : x ∈ ball (0:X) A.R) :
    M.W (ν+2) e.w i (M.L e.w e.q (u e.w e.p)) x j =
    before U (M.load ν u j) (e,i) x + M.jump ν u j (e,i) x := by
  change _ = M.W (ν+2) e.w i (M.L e.w e.p (u e.w e.p)) x j + _
  rw [M.rows _ _ _ _ _ _ hx,M.rows _ _ e.p _ _ _ hx,jump,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [sub_mul,add_comm]
  exact (sub_add_cancel _ _).symm

theorem comm_eq (j) (t : U.Edge × ι) (x) :
    M.comm ν u j t x = t.1.gap⁻¹*M.jump ν u j t x := by
  simp only [comm,jump,slope,Finset.mul_sum,mul_assoc]

theorem quot_field (j) (e : U.Edge) (i x) :
    M.W ν e.w i (quot u e) x j = slope U (M.field ν u j) (e,i) x := by
  rw [quot,map_smul,map_sub]
  rfl

theorem residue_field (b : Fin m → Ω → Param m → V) (j) (e : U.Edge) (i x) :
    M.W ν e.w i (residue u b e) x j =
    rem U (M.field ν u j) (fun l => M.field ν (b l) j) (e,i) x := by
  simp only [residue,map_smul,map_sub,map_sum,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply]
  rfl

theorem quot_load (j) (e : U.Edge) (i x) (hx : x ∈ ball (0:X) A.R) :
    M.W (ν+2) e.w i (M.L e.w e.q (quot u e)) x j =
    slope U (M.load ν u j) (e,i) x - M.comm ν u j (e,i) x := by
  simp only [quot,map_smul,map_sub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [M.jump_eq _ _ _ e i x hx,M.comm_eq ν u]
  change _ = e.gap⁻¹ * (M.W (ν+2) e.w i (M.L e.w e.q (u e.w e.q)) x j -
    before U (M.load ν u j) (e,i) x) - e.gap⁻¹ * _
  ring

end Marking
end Ricci5.Kummer.AxialGauge
