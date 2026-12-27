import Ricci5.KummerB2Test
import Ricci5.KummerB2ChangeWeight

/-! # Uniform regularity of the inverse on arbitrary indexed families -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

namespace Atlas
variable {A : Atlas Ω ι V} {S : Set Ω} {τ : Λ → Ω} {v : Λ → V}

theorem ChartEstimate.values (h : A.ChartEstimate S ν) (k : ∀ l, τ l ∈ S)
    (b : Controlled A.R (A.fields (ν+2) τ (fun l => A.op (τ l) (v l)))) :
    Values A.R (A.fields ν τ v) := by
  obtain ⟨M,m,z⟩ := tests b
  intro j r hr
  obtain ⟨C,c,d⟩ := h r hr
  refine ⟨C*M,mul_nonneg c m,?_⟩
  intro t x hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (d _ (k t.1) _ _ (z t.1) t.2 x hx)

variable [shape : FlatShape]
theorem ChartEstimate.control (h : A.ChartEstimate S ν) (k : ∀ l, τ l ∈ S)
    (b : Controlled A.R (A.fields (ν+2) τ (fun l => A.op (τ l) (v l)))) :
    Controlled A.R (A.fields ν τ v) :=
  (A.equation _ _ _).all (A.charts τ) (A.regular _ _ _) (h.values k b) b

structure Solvable (A : Atlas Ω ι V) (S : Set Ω) : Prop where
  bijective : ∀ w ∈ S, Function.Bijective (A.op w)
  bound : ∀ ν ∈ Ioo (0:ℝ) 2, A.ChartEstimate S ν

end Atlas
end Ricci5.Kummer.AxialGauge
