import Ricci5.FibreDensity
import Ricci5.KummerTraceRigidity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.ChartInvariance
import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative

/-! The coordinate contraction of the Levi-Civita derivative coincides
with the divergence integrated by the closed-manifold theorem. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal Bundle
namespace Ricci5.CompactFibre
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [I.Boundaryless] [T2Space X] [CompactSpace X] [SigmaCompactSpace X]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {G : ℝ → SmoothRiemannianMetric I X} {t : ℝ}

open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix chartModelBasis chartCoeffOnE
  chartCoeffOnE_contDiffOn)

variable {g : CoordinateSpace 4 → CoordinateMatrix 4}
  {W : CoordinateSpace 4 → CoordinateSpace 4} {q : CoordinateSpace 4}

def basisLine (y : E) (i : Fin (Module.finrank ℝ E)) (t : ℝ) :=
  y + t • (chartModelBasis E i)

theorem basisLine_deriv {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y)
    (i : Fin (Module.finrank ℝ E)) :
    HasDerivAt (fun t => f (basisLine y i t))
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv i f y) 0 := by
  have a : HasDerivAt (basisLine y i) (chartModelBasis E i) 0 := by
    simpa only [id_eq,one_smul] using!
      (((hasDerivAt_id (0:ℝ)).smul_const (chartModelBasis E i)).const_add y)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq _ a (by simp [basisLine])

def line4 (q : CoordinateSpace 4) (i : Fin 4) (t : ℝ) :=
  q + t • (Pi.single i (1:ℝ) : CoordinateSpace 4)

theorem density_rate (h : RegularAt g q) (i : Fin 4) :
    HasDerivAt (fun t => Real.sqrt (g (line4 q i t)).det) (densityRate g q i) 0 := by
  have entries (j k : Fin 4) : HasDerivAt (fun t => g (line4 q i t) j k)
      (gradM g q i j k) 0 :=
    time_line ((h.smooth j k).differentiableAt (by norm_num)) i
  have a := hasDerivAt_sqrt_det_eq_half_trace_inv_mul (fun t => g (line4 q i t))
    (gradM g q i) 0 entries (by simpa [line4] using! h.at_point.det_pos)
  simpa only [line4,zero_smul,add_zero,densityRate] using! a

structure CoordinatesAt (G : SmoothRiemannianMetric I X)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : X → Type _)⟯) (α x : X)
    (e : Fin 4 ≃ Fin (Module.finrank ℝ E))
    (g : CoordinateSpace 4 → CoordinateMatrix 4)
    (W : CoordinateSpace 4 → CoordinateSpace 4) (q : CoordinateSpace 4) : Prop where
  source : x ∈ (chartAt H α).source
  metric : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), g (line4 q i t) =
    (chartGramMatrix (I:=I) G α ((extChartAt I α).symm
      (basisLine (extChartAt I α x) (e i) t))).submatrix e e
  field : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), W (line4 q i t) i =
    chartCoeffOnE (I:=I) α Y (e i) (basisLine (extChartAt I α x) (e i) t)

variable {J : SmoothRiemannianMetric I X} {Y : Cₛ^∞⟮I; E, (TangentSpace I : X → Type _)⟯}
  {α x : X} {e : Fin 4 ≃ Fin (Module.finrank ℝ E)}

theorem CoordinatesAt.location (p : CoordinatesAt J Y α x e g W q) :
    x ∈ (extChartAt I α).source := by
  rw [extChartAt_source_eq_chartAt_source]
  exact p.source

theorem CoordinatesAt.density (p : CoordinatesAt J Y α x e g W q) (i : Fin 4) :
    ∀ᶠ t in 𝓝 (0:ℝ), chartDensityOnE (I:=I) J α (basisLine (extChartAt I α x) (e i) t)
      = Real.sqrt (g (line4 q i t)).det := by
  filter_upwards [p.metric i] with t ht
  rw [ht,Matrix.det_submatrix_equiv_self]
  rfl

theorem CoordinatesAt.value (p : CoordinatesAt J Y α x e g W q) :
    chartDensity (I:=I) J α x=Real.sqrt (g q).det := by
  simpa only [line4,basisLine,zero_smul,add_zero,chartDensityOnE,
    (extChartAt I α).left_inv p.location] using! (p.density 0).self_of_nhds

theorem CoordinatesAt.partial_flux (p : CoordinatesAt J Y α x e g W q)
    (h : RegularAt g q) (hw : ∀ i, DifferentiableAt ℝ (fun y => W y i) q) (i : Fin 4) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (e i)
      (fun y => chartCoeffOnE (I:=I) α Y (e i) y * chartDensityOnE (I:=I) J α y)
      (extChartAt I α x) =
      partialDeriv (fun y => W y i) i q * Real.sqrt (g q).det + W q i * densityRate g q i := by
  let y := extChartAt I α x
  have ht := (extChartAt I α).map_source p.location
  have hn : (extChartAt I α).target ∈ 𝓝 y :=
    (isOpen_extChartAt_target (I:=I) α).mem_nhds ht
  have a := (chartCoeffOnE_contDiffOn (I:=I) α Y (e i) y ht).contDiffAt hn
  have b := (chartDensityOnE_contDiffOn (I:=I) J α y ht).contDiffAt hn
  have d := basisLine_deriv ((a.mul b).differentiableAt (by simp)) (e i)
  have c : HasDerivAt (fun t => W (line4 q i t) i)
      (partialDeriv (fun y => W y i) i q) 0 := time_line (hw i) i
  have rate := c.fun_mul (density_rate h i)
  have zero : line4 q i 0=q := by simp [line4]
  rw [zero] at rate
  apply d.unique
  apply rate.congr_of_eventuallyEq
  filter_upwards [p.field i,p.density i] with t he hd
  exact congrArg₂ (· * ·) he.symm hd

theorem CoordinatesAt.divergence (p : CoordinatesAt J Y α x e g W q)
    (h : RegularAt g q) (hw : ∀ i, DifferentiableAt ℝ (fun y => W y i) q) :
    divergenceG (I:=I) J Y x = vectorDiv g W q := by
  rw [voss_weyl_divergence_formula (I:=I) J α Y p.source,localDivergence,
    ← e.sum_comp,p.value,← density_vectorDiv h W]
  congr 1
  exact Finset.sum_congr rfl fun i _ => p.partial_flux h hw i

end Ricci5.CompactFibre
