import Ricci5.KummerB2Squares

/-! # The normal component is quadratic in the exact mode velocities -/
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

variable {C : ℝ}
local notation "O" => Observation U a C ι
namespace Solved
variable (s : Solved (a:=a) (ν:=ν) B c)
  (h : M.Inputs U a) (v : ν < 2) (b : 0 ≤ C)

include s h v b

theorem strain_scaled (j k) : Estimate A.R (fun t : O => t.weight M.s ν * t.freq)
    (fun t x => pathTensor (B.T c t.w t.i) t.P t.u 0 x j k) :=
  Estimate.sum fun l => (Observation.restrict (s.tensor_bound h v l j k)).mul
    (Observation.speedZ b l)

theorem raised_scaled (j k) : Estimate A.R (fun t : O => t.weight M.s ν * t.freq)
    (fun t x => ((M.H c t.w t.p t.i x)⁻¹ * pathTensor (B.T c t.w t.i) t.P t.u 0 x) j k) :=
  Estimate.sum fun l => (s.strain_scaled h v b l k).left
    (Observation.plain (s.scalar.inverses s.metric j l))

theorem strong_normal [FlatShape] : Estimate A.R
    (fun t : O => (t.weight M.s ν * t.freq) * (t.weight M.s ν * t.freq))
    (fun t x => Axis.NN (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x) := by
  have t0 := (Estimate.sum (fun j => Estimate.sum fun k =>
    (s.raised_scaled h v b j k).mul (s.raised_scaled h v b k j))).scale (-1/2)
  refine t0.congr ?_
  intro t x hx
  dsimp only
  rw [s.square_eq t hx,← Matrix.mul_assoc]
  rfl

theorem normal_defect [FlatShape] : Estimate A.R (fun t : O => t.rate M.s ν)
    (fun t x => Axis.NN (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x) :=
  Observation.square s.radii s.exponent_pos (s.strong_normal h v b)

end Solved
end Marking
end Ricci5.Kummer.AxialGauge
