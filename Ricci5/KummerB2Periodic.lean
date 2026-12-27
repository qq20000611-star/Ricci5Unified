import Ricci5.KummerB2Descent

/-! # Periodicity of the intrinsic gauge from the metric alone -/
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

open Schauder.SecondOrder.Change
variable {w' : Ω} {P' : Param 2 → Param m} {u' : Param 2}
  {T : V → V} {F : X → X} {i k : ι} {x : X}

def translate (τ : ℝ) (u : Param 2) := u + τ • Pi.single 0 (1:ℝ)

def PeriodicMetric (M : Marking A Ω m) (c : Ω → Param m → ℝ)
    (w : Ω) (P : Param 2 → Param m) (τ : ℝ) :=
  ∀ u i x, x ∈ ball (0:X) A.R →
    M.fibre c w i (P u) x = M.fibre c w i (P (translate τ u)) x

def Periodic (B : M.Correction U) (c : Ω → Param m → ℝ)
    (w : Ω) (P : Param 2 → Param m) (τ : ℝ) :=
  ∀ u i x, x ∈ ball (0:X) A.R →
    (∀ z, pathLift (B.vector w i) P (translate τ u) z x = pathLift (B.vector w i) P u z x) ∧
    Axis.product (M.fibre c w i) (B.vector w i) P (translate τ u) x =
      Axis.product (M.fibre c w i) (B.vector w i) P u x ∧
    Axis.gauge (B.vector w i) P (translate τ u) x = Axis.gauge (B.vector w i) P u x

variable {τ : ℝ}

theorem PeriodicMetric.link (h : M.PeriodicMetric c w P τ) (u i x)
    (hx : x ∈ ball (0:X) A.R) : M.Link c id w w P P u (translate τ u) i i id x := by
  refine ⟨hx,hx,contDiffAt_id,?_,?_⟩
  · intro v
    exact Eventually.of_forall fun y => by simp [pullForm,Local.jac_id]
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact Eventually.of_forall fun r => by
    have t : translate τ u + (r-u) = translate τ r := by unfold translate; abel
    simpa only [t,Local.pb,Local.jac_id,id_eq,Matrix.transpose_one,one_mul,mul_one]
      using! h r i y hy

theorem PeriodicMetric.matches (h : M.PeriodicMetric c w P τ) (u) :
    M.Matches c id w w P P u (translate τ u) :=
  fun i x hx => ⟨i,id,h.link u i x hx⟩

theorem Solved.periodic [FlatShape] (s : Solved (a:=a) (ν:=ν) B c) (sep : M.Separated)
    (a : ∀ u, Admissible U w P u) (h : M.PeriodicMetric c w P τ) :
    Periodic B c w P τ := by
  intro u i x hx
  have d := descent s (a u) (a _) (h.matches u) sep (h.link u i x hx)
  have r z : pathLift (B.vector w i) P (translate τ u) z x =
      pathLift (B.vector w i) P u z x := by
    simpa only [Local.jac_id,id_eq,Matrix.one_mulVec] using! (d.shifts z).symm
  refine ⟨r,?_,?_⟩
  · rw [Axis.product_eq,Axis.product_eq,r,h u i x hx]
  · rw [Axis.gauge_eq,Axis.gauge_eq,r]

end Marking
end Ricci5.Kummer.AxialGauge
