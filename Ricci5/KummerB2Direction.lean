import Ricci5.KummerB2SourceLinearity
import Ricci5.KummerB2Solved
import Ricci5.KummerB2Unique

/-! # Intrinsic gauge equation for both parameter directions -/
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
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

variable {B : M.Correction U} {w : Ω} {P : Param 2 → Param m} {u : Param 2}

def Equation (M : Marking A Ω m) (c : Ω → Param m → ℝ)
    (w : Ω) (P : Param 2 → Param m) (u : Param 2) (j : Fin 2) (v : V) :=
  ∀ i x, x ∈ ball (0:X) A.R →
    roughOne (M.fibre c w i (P u)) (M.cov w i v) x =
      bianchi (M.fibre c w i (P u)) (Local.changeRate (M.fibre c w i) P u j) x

def Correction.dual (B : M.Correction U) (c : Ω → Param m → ℝ)
    (w : Ω) (P : Param 2 → Param m) (u : Param 2) (j : Fin 2) : V :=
  ∑ l, ShiftedSlice.speed P u j l • c w (P u) • B.b l w (P u)

theorem Correction.path_lower (B : M.Correction U) (c : Ω → Param m → ℝ)
    (w : Ω) (P : Param 2 → Param m) (u : Param 2) (j : Fin 2)
    (i x) (hx : x ∈ ball (0:X) A.R) :
    lowerField (M.fibre c w i (P u)) (pathLift (B.vector w i) P u j) x =
      M.cov w i (B.dual c w P u j) x := by
  have a : pathLift (B.vector w i) P u j x =
      ∑ l, ShiftedSlice.speed P u j l • B.vector w i l (P u) x := by
    funext k
    simp [pathLift,Finset.sum_apply,mul_comm]
  have e l : M.fibre c w i (P u) x *ᵥ B.vector w i l (P u) x =
      M.cov w i (c w (P u) • B.b l w (P u)) x := by
    rw [map_smul]
    exact B.lower c _ _ _ _ _ hx
  rw [lowerField,a,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,e,Correction.dual,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply]


namespace Solved
variable (s : Solved (a:=a) (ν:=ν) B c)
    (sm : ContDiffAt ℝ 3 P u) (hp : P u ∈ U.dom w)
variable [FlatShape]
include s sm hp

theorem dual (j) : M.Equation c w P u j (B.dual c w P u j) := by
  intro i x hx
  have t l := B.intrinsic s.scalar s.metric l w (P u) hp i x hx
  have a l : M.cov w i (M.lap c w (P u) (c w (P u) • B.b l w (P u))) x =
      bianchi (M.fibre c w i (P u)) (ShiftedSlice.variation (M.fibre c w i) l (P u)) x :=
    (s.scalar.rough _ w _ hp i _ x hx).symm.trans (t l)
  rw [s.scalar.rough _ _ _ hp _ _ _ hx,Local.source (s.regular hp hx sm)]
  simp only [Correction.dual,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply] at a ⊢
  simp only [a]

theorem unique (sep : M.Separated) (j v) : M.Equation c w P u j v ↔ v = B.dual c w P u j := by
  constructor
  · intro e
    exact intrinsic_ext B sep s.scalar w _ hp fun i x hx => (e i x hx).trans
      (s.dual sm hp j i x hx).symm
  rintro rfl
  exact s.dual sm hp j

theorem unique_dual (sep : M.Separated) (j) : ∃! v, M.Equation c w P u j v :=
  ⟨_,s.dual sm hp j,fun v => (s.unique sm hp sep j v).mp⟩

end Solved
end Marking
end Ricci5.Kummer.AxialGauge
