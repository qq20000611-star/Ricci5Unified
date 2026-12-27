import Ricci5.KummerResponseSlice

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both directions used by the shifted-slice construction are the
actual unique solutions of the chart equation for the path speed. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight
local notation "∞" => (⊤ : ℕ∞)
variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ m ρ C : ℝ}
    {hm : 0 < m} {L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ}
    {u : Tip → ℝ} {y : Resolved} {x : E}
open LocalMetric
set_option synthInstance.maxSize 8192
variable {φ : CoordinateSpace 2 → CoordinateSpace 16} {z : CoordinateSpace 2}

def cutLift (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (φ : CoordinateSpace 2 → CoordinateSpace 16) (z : CoordinateSpace 2) (a : Fin 2)
    (y : Resolved) :=
  additiveShift m (tipParameter (φ z))
    (responseForm L (tipParameter ∘ φ) z (Pi.single a 1)) y

theorem cut_lift_eq (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (reg : DifferentiableAt ℝ φ z) (a : Fin 2) (hx : x ∈ ball (p y).center δ) :
    pathLift (cutSliceFields m L y) φ z a x = cutLift m L φ z a y x := by
  let v := tipParameter ∘ φ
  let h := fderiv ℝ v z (Pi.single a 1)
  have dv : DifferentiableAt ℝ v z :=
    (tipParameter_smooth.contDiffAt.differentiableAt (by simp)).comp z reg
  have he (i : Tip) : speed φ z a (tipIndex i) = h i := by
    have der := (hasFDerivAt_apply (𝕜:=ℝ) i (v z)).comp z dv.hasFDerivAt
    exact congrArg (fun T : CoordinateSpace 2 →L[ℝ] ℝ => T (Pi.single a 1)) der.fderiv
  change _ = additiveShift m (v z) (L (v z) h) y x
  rw [response_shift_sum m (v z) h _ y hx]
  funext k
  unfold pathLift
  rw [← Equiv.sum_comp tipIndex,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,Pi.smul_apply,smul_eq_mul,mul_comm]
  simp only [cutSliceFields,Equiv.symm_apply_apply]
  rfl

theorem cut_lift_period (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    {c : CoordinateSpace 2} (per : ∀ᶠ v in 𝓝 z, φ (v+c) = φ v)
    (reg : DifferentiableAt ℝ φ (z+c)) (a : Fin 2) (y : Resolved) :
    cutLift m L φ (z+c) a y = cutLift m L φ z a y := by
  have der : DifferentiableAt ℝ (tipParameter ∘ φ) (z+c) :=
    (tipParameter_smooth.contDiffAt.differentiableAt (by simp)).comp _ reg
  have e := responseForm_period L (z:=z) (c:=c)
    (per.mono fun _ h => congrArg tipParameter h) der
  unfold cutLift
  rw [per.self_of_nhds,e]

end Ricci5.Kummer.RealGeometry
