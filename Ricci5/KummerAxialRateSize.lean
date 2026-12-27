import Ricci5.KummerAxialRateCompare

/-! # Rescaled sum of absolute values on each axial line -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

open Kummer.Main SpanGauge
open Microscope (sample Focus atTime angle)
open CapScale (dilate)
open Panel (Stage)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {A : Tensor}
    {f : Focus a} {i₀ : Tip} {d₀ : Bool}

def size (s : ℝ) (j : J) (U : J → Field) (z : Y) :=
  |column s j (live U z)| + s^2 * |column s j (velocity U z)| +
     s^2 * |column s j (accel U z)|

def Ready (U : J → Field) (z : Y) : Prop :=
   (∀ j, DifferentiableAt ℝ (fun v => U j (v,z.2)) z.1) ∧
   (∀ j, ContDiffAt ℝ 2 (AtlasHeat.slice (U j) z.1) z.2)

omit [FlatShape] in
theorem nonneg : 0 ≤ size s j U z := by unfold size; positivity

omit [FlatShape] in
theorem equal {d : ℝ} (a : 0 ≤ d) (s : ℝ) (j : J) (k : Ready U z)
    (e : u ∈ Ioo (0:ℝ) 1) :
    total (test s z.1 u z.2 (d • column s j) U) (u,0) = d * size s j U z := by
  rw [SpanGauge.total,at_center,time e k.1,space _ _ _ k.2]
  simp only [smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg (sq_nonneg s),size]
  ring

omit [FlatShape] in
theorem interior {D : ℝ} (a : Reading.Admits D r t) (b : t ∈ Ioo 0 D) :
    Reading.center D r t ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_lt ?_ (a.lower b.1),a.upper b.2⟩
  cases Reading.early r t <;> norm_num [Weighted.start]

end Ricci5.AxialRate
