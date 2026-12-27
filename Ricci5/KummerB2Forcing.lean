import Ricci5.KummerB2Rescaled

/-! # The transverse Bianchi source in the scale charts -/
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
variable {c : Ω → Param m → ℝ}

def source (M : Marking A Ω m) (l : Fin m) (w p i) :=
  bianchi (M.G w p i) (M.delta l w p i)

/-- In polar weight conventions a raw pullback of a covector equals
the scale times its physical reading. -/
def Represents (M : Marking A Ω m) (U : Region Ω m) (l : Fin m) (u : Ω → Param m → V) :=
  ∀ w p, p ∈ U.dom w → ∀ i x, x ∈ ball (0:X) A.R →
    M.s w i • M.read w i (u w p) x = M.source l w p i x

namespace SmoothMetric
variable (h : M.SmoothMetric U)
include h

theorem delta (l j k) :
    Mixed U A.R (fun w p i x => M.delta l w p i x j k) :=
  (h.1 j k).derivative l

theorem d_delta (w p) (hp : p ∈ U.dom w) (i x) (hx : x ∈ ball (0:X) A.R) (l j k) :
    DifferentiableAt ℝ (fun y => M.delta l w p i y j k) x :=
  ((h.delta l j k).values.smooth w hp i hx).differentiableAt (by simp)

end SmoothMetric

namespace Inputs
variable (h : M.Inputs U a)
include h

theorem nabla (l b j k) :
    Rated U A.R (profile a M.s)
      (fun w p i x => nablaTensor (M.G w p i) (M.delta l w p i) x b j k) :=
  (((h.rate l j k).part b).sub (Rated.sum fun t =>
    (h.rate l t k).mul_left (h.metric.gamma t b j))).sub
    (Rated.sum fun t => (h.rate l j t).mul_left (h.metric.gamma t b k))

theorem source (l j) :
    Rated U A.R (profile a M.s) (fun w p i x => M.source l w p i x j) := by
  have d : Rated U A.R (profile a M.s)
      (fun w p i x => fibreDiv (M.G w p i) (M.delta l w p i) x j) :=
    Rated.sum fun b => Rated.sum fun k => (h.nabla l b j k).mul_left (h.metric.2 b k)
  have e : Rated U A.R (profile a M.s)
      (fun w p i x => D (fibreTrace (M.G w p i) (M.delta l w p i)) j x / 2) := by
    refine ((h.trace_rate l).part j).mul_right (Mixed.scalar U _ (2:ℝ)⁻¹) |>.congr ?_
    rintro ⟨t,i⟩ x _
    simp only [div_eq_mul_inv,sample,dx]
    rfl
  exact d.sub e

theorem source_target (r : Radii a M.s) (k : ν < 2) (l j) :
    Rated U A.R (target a M.s ν) (fun w p i x => M.source l w p i x j) :=
  (h.source l j).change r.profile_pos (r.desired k)

theorem source_mixed (r : Radii a M.s) (l j) :
    Mixed U A.R (fun w p i x => M.source l w p i x j) :=
  (h.source_target r (show (1:ℝ) < 2 by norm_num) l j).mixed
    (r.pow_pos _) (r.bounded (by norm_num))

end Inputs
end Marking
end Ricci5.Kummer.AxialGauge
