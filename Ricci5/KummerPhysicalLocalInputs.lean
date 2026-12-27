import Ricci5.KummerPhysicalProblem

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Separate input from the metric degeneration and the local PDE.
The metric subsequence may depend on the family. Its limits and
the interior estimates do not assert the weighted supremum estimate. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup

structure Shrinking (D : ℕ → Geometry) : Prop where
  cap : Tendsto (fun n => (D n).scale.a) atTop (𝓝 0)
  cut : Tendsto (fun n => (D n).scale.S) atTop (𝓝 0)
  ratio : Tendsto (fun n => (D n).scale.a^2/(D n).scale.S) atTop (𝓝 0)

theorem Shrinking.subseq {D : ℕ → Geometry} (h : Shrinking D)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : Shrinking (D ∘ φ) :=
  ⟨h.cap.comp hm.tendsto_atTop,h.cut.comp hm.tendsto_atTop,h.ratio.comp hm.tendsto_atTop⟩

structure Limits (D : ℕ → Geometry) (c d : Tip → ℝ) (C : ℝ) : Prop where
  cap_pos : ∀ b, 0<c b
  cone_pos : ∀ b, 0<d b
  flat_pos : 0<C
  cap : ∀ b, CapBlowup.SmallCorrection (fun n => (D n).scale) (c b) (fun n => (D n).cap b)
  flat : FlatCone.FlatControl Exterior.domain C (fun n => (D n).flat)
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      FlatCone.FlatControl punctured (d b) (zoom r (fun n => (D (φ n)).cone b))

def MetricLimits (family : Set Geometry) : Prop :=
  ∀ D : ℕ → Geometry, (∀ n, D n ∈ family) → Shrinking D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c d C, Limits (D ∘ φ) c d C

structure InteriorBounds (D : ℕ → Geometry) (ν : ℝ) (u : ℕ → OneForm) : Prop where
  cap : ∀ b i, OpenC2Bounds univ (fun n => realCap (D n).scale (-ν) (u n) b i)
  flat : OpenC2Bounds Exterior.domain (fun n => onCover (u n))
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      OpenC2Bounds punctured (pull r ν (fun n => lifted (u (φ n)) b))

def LocalEstimates (family : Set Geometry) (ν α : ℝ) : Prop :=
  ∀ D : ℕ → Geometry, (∀ n, D n ∈ family) → Shrinking D →
    ∀ c d C, Limits D c d C → ∀ u f : ℕ → OneForm,
      (∀ n, Problem (D n) ν α (u n) (f n) 1) →
      (∀ n, atWeight (D n) ν (u n) 1) → InteriorBounds D ν u

end Physical
end Ricci5.Kummer.Concentration
