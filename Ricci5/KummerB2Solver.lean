import Ricci5.KummerB2Strong
import Ricci5.KummerB2Invert
import Ricci5.KummerB2Gap

/-! # Smooth weighted inversion at a single threshold for all weights -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical ChartCompactness
open FlatHodge hiding OneForm
open FlatCone.Blowup MetricBounds
variable [shape : FlatShape] {A : Atlas Ω ι V}

namespace PhysicalAtlas
variable {H : PhysicalAtlas A} {τ : ℕ → Ω} {v : ℕ → V} {y : ℕ → Resolved} {e : ℕ → ℝ}

variable {ε C : ℝ}

theorem Estimate.injective (z : H.Estimate ν ε C) {w} (hw : H.a w < ε) (v)
    (h : A.op w v = 0) : v = 0 := by
  have test : A.Test (ν+2) w (A.op w v) 0 := h.symm ▸ A.test_zero (ν+2) w
  have b := z w hw v _ test
  rw [mul_zero] at b
  exact (H.faithful w) (((H.realizes w v).eq_zero b).trans (map_zero _).symm)

theorem Estimate.charts (z : H.Estimate ν ε C) (c : 0 ≤ C) :
    A.ChartEstimate {w | H.a w < ε} ν := by
  intro r hr
  obtain ⟨B,b,k⟩ := H.compare ν r hr
  refine ⟨B*C,mul_nonneg b c,?_⟩
  intro w hw v M test i x hx
  rw [mul_assoc]
  exact (k _ _ _ _ hx).1.trans (mul_le_mul_of_nonneg_left (z w hw v M test _) b)

theorem Models.solver_on {domain : Set Ω} (h : H.Models) (T : Realization A)
    {c D₀ : ℝ} (hc : 0 < c) (s : ∀ w ∈ domain, ∀ i, A.s w i ∈ Icc (c*H.a w) D₀) :
    ∃ ε : ℝ, 0 < ε ∧ A.Solvable {w | w ∈ domain ∧ H.a w < ε} := by
  obtain ⟨ε,C,he,hC,z⟩ := h.estimate (ν:=1) (by norm_num) (by norm_num)
  refine ⟨ε,he,fun w hw => T.bijective w (z.injective hw.2),?_⟩
  intro ν hν
  obtain ⟨δ,B,hd,hB,t⟩ := h.estimate hν.1 hν.2
  let S := {w | (w ∈ domain ∧ H.a w < ε) ∧ δ ≤ H.a w}
  have k : A.ChartEstimate S 1 := (z.charts hC.le).mono (fun _ hw => hw.1.2)
  have e : A.ChartEstimate S ν := k.change (b:=D₀) (mul_pos hc hd)
    (fun w hw i => ⟨(mul_le_mul_of_nonneg_left hw.2 hc.le).trans (s w hw.1.1 i).1,(s w hw.1.1 i).2⟩) ν
  apply ((t.charts hB.le).union e).mono
  intro w hw
  exact (lt_or_ge (H.a w) δ).imp id fun a => ⟨hw,a⟩

theorem Models.solver (h : H.Models) (T : Realization A)
    {c D₀ : ℝ} (hc : 0 < c) (s : ∀ w i, A.s w i ∈ Icc (c*H.a w) D₀) :
    ∃ ε : ℝ, 0 < ε ∧ A.Solvable {w | H.a w < ε} := by
  simpa only [Set.mem_univ,true_and] using h.solver_on (domain:=univ) T hc (fun w _ => s w)

end PhysicalAtlas
end Ricci5.Kummer.AxialGauge
