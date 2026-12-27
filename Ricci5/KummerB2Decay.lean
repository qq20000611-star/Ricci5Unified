import Ricci5.KummerB2Radii
import Ricci5.KummerB2Density

/-! # Parameter decay of the volume density -/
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
variable {a : Ω → ℝ}

/-- Derivatives of positive parameter order. The first derivative is
controlled in every mixed seminorm, hence so is every higher one. -/
structure Inputs (M : Marking A Ω m) (U : Region Ω m) (a : Ω → ℝ) : Prop where
  metric : M.SmoothMetric U
  rate : ∀ l j k, Rated U A.R (profile a M.s) (fun w p i x => M.delta l w p i x j k)

namespace Inputs
variable (h : M.Inputs U a)
include h
theorem target_rate (hi : ν < 2) (r : Radii a M.s) (l j k) :
    Rated U A.R (target a M.s ν) (fun w p i x => M.delta l w p i x j k) :=
  (h.rate l j k).change r.profile_pos (r.desired hi)

theorem trace_rate (l) :
    Rated U A.R (profile a M.s)
      (fun w p i x => trace ((M.G w p i x)⁻¹ * M.delta l w p i x)) :=
  Rated.sum (fun j => Rated.sum (fun k => (h.rate l k j).mul_left (h.metric.2 j k)))

theorem density_rate (l) :
    Full U (fun w p i => qd M.density l w p i / profile a M.s w i) := by
  refine ((((h.trace_rate l).center A.pos).scale (1/2)).mul h.metric.density).congr ?_
  intro w p hp i
  dsimp only
  rw [h.metric.d_density w p hp]
  ring

theorem density_decay (r : Radii a M.s) (l) :
    Full U (fun w p i => qd M.density l w p i / power a M.s exponent w i) := by
  have e := (((h.trace_rate l).change r.profile_pos r.raw).center A.pos).scale (1/2)
  refine (e.mul h.metric.density).congr ?_
  intro w p hp i
  dsimp only
  rw [h.metric.d_density w p hp]
  ring
end Inputs

end Marking
end Ricci5.Kummer.AxialGauge
