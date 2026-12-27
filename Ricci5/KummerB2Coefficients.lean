import Ricci5.KummerB2Solved
import Ricci5.KummerB2Loss

/-! # Scaled coefficients of the quadratic and bracket terms -/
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

open OrthogonalSlice (lieMetric)
include s

theorem field_bound (l j) :
    Rated U A.R (target a M.s ν) (fun w p i x => B.vector w i l p x j) :=
  s.bounds.vector s.metric s.radii l j

theorem field_uniform (l j) : Mixed U A.R (fun w p i x => B.vector w i l p x j) :=
  s.bounds.mixed s.metric s.radii s.exponent_pos l j

theorem bracket_bound (l r j) : Rated U A.R (target a M.s ν) (fun w p i x =>
    verticalBracket (B.vector w i l p) (B.vector w i r p) x j) :=
  Rated.sum fun k => ((s.field_bound l k).mul_right ((s.field_uniform r j).part k)).sub
    ((s.field_bound r k).mul_right ((s.field_uniform l j).part k))

include h v

theorem tensor_bound (l j k) :
    Rated U A.R (target a M.s ν) (fun w p i x => B.T c w i l p x j k) :=
  s.bounds.mode h s.scalar s.radii v l j k

theorem tensor_uniform (l j k) : Mixed U A.R (fun w p i x => B.T c w i l p x j k) :=
  s.bounds.mode_mixed h s.scalar s.radii ⟨s.exponent_pos,v⟩ l j k

theorem transport_bound (l r j k) : Rated U A.R (target a M.s ν) (fun w p i x =>
    lieMetric (B.T c w i l p) (B.vector w i r p) x j k) :=
  Rated.sum fun d =>
    ((((s.tensor_bound h v l j k).part d).mul_left (s.field_uniform r d)).add
      ((s.tensor_bound h v l d k).mul_left ((s.field_uniform r d).part j))).add
      ((s.tensor_bound h v l j d).mul_left ((s.field_uniform r d).part k))

theorem quadratic_bound (l r j k) : Rated U A.R (target a M.s ν) (fun w p i x =>
    (B.T c w i l p x * ((M.H c w p i x)⁻¹ * B.T c w i r p x)) j k) := by
  simp only [Matrix.mul_apply]
  exact Rated.sum fun d => (s.tensor_bound h v l j d).mul_right
    (Mixed.sum fun e => (s.scalar.inverses s.metric d e).mul (s.tensor_uniform h v r e k))

theorem term_bound (l r j k) : Rated U A.R (target a M.s ν) (fun w p i x =>
    lieMetric (B.T c w i l p) (B.vector w i r p) x j k -
    D (fun z => B.T c w i l z x j k) r p +
    (B.T c w i l p x * ((M.H c w p i x)⁻¹ * B.T c w i r p x)) j k) :=
  ((s.transport_bound h v l r j k).sub ((s.tensor_bound h v l j k).derivative r)).add
    (s.quadratic_bound h v l r j k)

end Solved
end Marking
end Ricci5.Kummer.AxialGauge
