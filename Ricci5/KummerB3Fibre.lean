import Ricci5.KummerB3Testing

/-! # Identification of the baseline and the projected residual -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

/-- The two material Hodge germs in one marking. No period germ in
the residual direction is needed to compute the projection. -/
structure Fibre (μ : Measure X) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : Axial → Matrix ι κ ℝ) (z : Axial) (i : ι) (β : κ → ℝ) (c d : ℝ)
    (u : X → Point) (Z : X → Test) where
  m : Marking μ H ι κ
  test : Testing m u Z i β
  dz : PeriodPath m
  dt : PeriodPath m
  alongZ : AlongZ dz p z
  alongT : AlongT dt p z
  axial : AxialJet dz
  phase : Phase μ u Z
  coeff : ∀ x, (u x).m.c = c
  drift : ∀ x, (u x).a.d₀ = d
  z₁ : ∀ x, dz.U 0 x = pull (test.E x) (u x).m.S
  z₂ : ∀ x, dz.W x = pull (test.E x) ((u x).m.dS 0)
  time : ∀ x, dt.U 0 x = pull (test.E x) (u x).m.T
  regular : Continuous (fun x => (Z x).eval (u x).m (.of (u x).residual))

/-- Formula (4) in any comparison frame. Its value on a velocity is
the derivative of the marked period, as proved in Fibre.derivative. -/
def Du (μ : Measure X) (u : X → Point) (Z : X → Test) (v : X → Mat) :=
  (-1/2:ℝ)*(∫ x, (Z x).eval (u x).m (v x) ∂μ)

namespace Fibre
variable {i : ι} {β : κ → ℝ} {p : Axial → Matrix ι κ ℝ} {z : Axial} {c d : ℝ}
  {u : X → Point} {Z : X → Test} (h : Fibre μ H p z i β c d u Z)

theorem baseline_eq :
    (fun x => (Z x).eval (u x).m (.of (u x).baseline)) =
     fun x => h.m.applyTo i β (h.dt.U 0) x - c*h.m.applyTo i β h.dz.second x -
       d*h.m.applyTo i β (h.dz.U 0) x := by
  rw [h.test.pairing]
  funext x
  have e : Matrix.of (u x).baseline = (u x).m.T -
      c • ((u x).m.dS 0 - square (u x).m.S (u x).m.b) - d • (u x).m.S := by
    rw [← h.coeff x,← h.drift x]; rfl
  have sm (r : ℝ) (A B : Mat) : tensorPair (r • A) B = r*tensorPair A B :=
    contract_smul _ _ _
  simp only [Marking.applyTo,e,pull_sub,pull_smul,pull_square (h.test.normal x).frame,
    MetricPath.second,h.z₁,h.z₂,h.time,tensor_sub,sm]

include h in
theorem baseline_integrable :
    Integrable (fun x => (Z x).eval (u x).m (.of (u x).baseline)) μ := by
  rw [h.baseline_eq]
  exact ((h.m.integrate i β (h.dt.integrable i)).1.sub'
    ((h.m.integrate i β (h.dz.second_integrable i)).1.const_mul c)).sub'
      ((h.m.integrate i β (h.dz.integrable i)).1.const_mul d)

theorem baseline :
    (-1/2:ℝ)*(∫ x, (Z x).eval (u x).m (.of (u x).baseline) ∂μ) =
      component i β (h.m.variation (h.dt.U 0)) -
      c * component i β (h.m.variation h.dz.second) -
      d * component i β (h.m.variation (h.dz.U 0)) := by
  obtain ⟨ti,te⟩ := h.m.integrate i β (h.dt.integrable i)
  obtain ⟨zi,ze⟩ := h.m.integrate i β (h.dz.integrable i)
  obtain ⟨wi,we⟩ := h.m.integrate i β (h.dz.second_integrable i)
  rw [h.baseline_eq,integral_sub (ti.sub' (wi.const_mul c)) (zi.const_mul d),
    integral_sub ti (wi.const_mul c),integral_const_mul,integral_const_mul,te,ze,we]
  ring

theorem derivative (r : PeriodPath h.m) (v : X → Mat)
    (matchJet : ∀ x, r.U 0 x = pull (h.test.E x) (v x)) :
    HasDerivAt (r.coord i β) (Du μ u Z v) 0 := by
  rw [Du,h.test.pairing,← funext matchJet,← (h.m.integrate i β (r.integrable i)).2]
  exact r.rate_coord i β

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

include h in
theorem residual_integrable :
    Integrable (fun x => (Z x).eval (u x).m (.of (u x).residual)) μ :=
  h.regular.integrable_of_hasCompactSupport (.of_compactSpace _)

include h in
theorem forcing_integrable :
    Integrable (fun x => forcingDensity (u x) (Z x)) μ := by
  have e (x) : forcingDensity (u x) (Z x) =
      (Z x).eval (u x).m (.of (u x).residual) -
      (Z x).eval (u x).m (.of (u x).baseline) -
      (Z x).eval (u x).m (.of (u x).pure) - h.phase.canceled c d x := by
    rw [(h.phase.jets x).split (h.phase.axial.ratio x) (h.phase.time.ratio x),
      h.coeff x,h.drift x,Phase.canceled]
    ring
  simp_rw [e]
  exact ((h.residual_integrable.sub' h.baseline_integrable).sub' h.test.pure.1).sub'
    (h.phase.cancel c d).1

end Fibre
end Ricci5.Kummer.Projection.Tensor
