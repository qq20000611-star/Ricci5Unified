import Ricci5.KummerB2Squares

/-! # Transverse bounds on the tangential component -/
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
theorem leading (j k) : Estimate A.R (fun t : O => t.weight M.s ν * t.freq^2)
    (fun t x => ∑ l, B.T c t.w t.i l t.p x j k * heat t.P t.u l) :=
  Estimate.sum fun l => (Observation.restrict (s.tensor_bound h v l j k)).mul
    (Observation.heat_bound b l)

theorem quadratic (j k) : Estimate A.R (fun t : O => t.weight M.s ν * t.freq^2)
    (fun t x => axialQuadratic (B.vector t.w t.i) (B.T c t.w t.i) t.P t.u x
      (M.H c t.w t.p t.i x)⁻¹ j k) := by
  apply Estimate.sum
  intro l
  apply Estimate.sum
  intro r
  exact (((Observation.restrict (s.term_bound h v l r j k)).mul
    (Observation.speedZ b l)).mul (Observation.speedZ b r)).cast (fun t => by unfold Observation.weight; ring)

theorem strong_horizontal [FlatShape] (j k) :
    Estimate A.R (fun t : O => t.weight M.s ν * t.freq^2)
      (fun t x => Axis.HH (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x j k /
        (M.s t.w t.i)^2) :=
  ((s.leading h v b j k).add (s.quadratic h v b j k)).congr
    fun t _ hx => (s.horizontal_eq t hx _ _).symm

theorem horizontal_defect [FlatShape] (j k) :
    Estimate A.R (fun t : O => t.rate M.s ν)
      (fun t x => Axis.HH (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x j k /
        (M.s t.w t.i)^2) :=
  Observation.lose s.radii (s.strong_horizontal h v b j k)

end Solved
end Marking
end Ricci5.Kummer.AxialGauge
