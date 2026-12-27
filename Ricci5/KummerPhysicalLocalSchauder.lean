import Ricci5.KummerRoughLocalTests
import Ricci5.KummerPhysicalKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Obtain the three local second derivative bounds of the Kummer
one-form from bounds on coefficients, values, and rough forcing. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder.SecondOrder

structure Inputs (D : ℕ → Geometry) (ν α : ℝ) (u : ℕ → OneForm)
    (c d : Tip → ℝ) (C : ℝ) : Prop where
  cap : ∀ b i, LocalTests univ α (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i))
    (scaledCap (c b)) (fun n => realCap (D n).scale (-ν) (u n) b i)
  flat : LocalTests Exterior.domain α (fun n => (D n).flat) (FlatCone.flatMetric C)
    (fun n => onCover (u n))
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      LocalTests punctured α (zoom r (fun n => (D (φ n)).cone b)) (FlatCone.flatMetric (d b))
        (pull r ν (fun n => lifted (u (φ n)) b))

variable {D : ℕ → Geometry} {c d : Tip → ℝ} {C ν α : ℝ} {u : ℕ → OneForm}
  {family : Set Geometry}

theorem Inputs.bounds (h : Inputs D ν α u c d C) (ha : 0<α) (hb : α<1)
    (shr : Shrinking D) (L : Limits D c d C) : InteriorBounds D ν u := by
  refine ⟨?_,?_,?_⟩
  · intro b i
    exact (h.cap b i).open_bound ha hb (fun p _ => scaledCap_pos (L.cap_pos b) p)
      (fun p _ => (L.cap b).metric shr.ratio i _ p tendsto_const_nhds)
  · exact h.flat.open_bound ha hb (fun p _ => FlatCone.flat_pos L.flat_pos p)
      (fun _ hp => L.flat.jets Exterior.domain_open hp tendsto_const_nhds)
  · intro b φ hm r hr hp ht
    have flat := L.cone b φ hm r hr hp ht
    exact (h.cone b φ hm r hr hp ht).open_bound ha hb (fun p _ => FlatCone.flat_pos (L.cone_pos b) p)
      (fun _ hq => flat.jets punctured_open hq tendsto_const_nhds)

/-- Solving the analytic part of the interior estimate leaves tests on
the actual K3 coefficients and the right-hand side in fixed frames. -/
def ChartInputs (family : Set Geometry) (ν α : ℝ) : Prop :=
  ∀ D : ℕ → Geometry, (∀ n, D n ∈ family) → Shrinking D →
    ∀ c d C, Limits D c d C → ∀ u f : ℕ → OneForm,
      (∀ n, Problem (D n) ν α (u n) (f n) 1) →
      (∀ n, atWeight (D n) ν (u n) 1) → Inputs D ν α u c d C

theorem ChartInputs.interior (tests : ChartInputs family ν α) (ha : 0<α) (hb : α<1) :
    LocalEstimates family ν α :=
  fun D mem shr c d C L u f h b => (tests D mem shr c d C L u f h b).bounds ha hb shr L

theorem ChartInputs.uniform (tests : ChartInputs family ν α) (ha : 0<α) (hb : α<1)
    (lo : 0<ν) (hi : ν<2) (models : MetricLimits family) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ D ∈ family, SmallScale D.scale ε →
      ∀ (u f : OneForm) (F : ℝ), Problem D ν α u f F → atWeight D ν u (C*F) :=
  uniform_weighted_sup lo hi models (tests.interior ha hb)

theorem ChartInputs.no_kernel (tests : ChartInputs family ν α) (ha : 0<α) (hb : α<1)
    (lo : 0<ν) (hi : ν<2) (models : MetricLimits family) :
    ∃ ε : ℝ, 0<ε ∧ ∀ D ∈ family, SmallScale D.scale ε → ∀ u : OneForm,
      Equations D u 0 → SmoothInCharts u → (∃ B, atWeight D ν u B) → u = 0 :=
  kernel_zero lo hi models (tests.interior ha hb)

end Physical
end Ricci5.Kummer.Concentration
