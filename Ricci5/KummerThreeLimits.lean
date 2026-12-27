import Ricci5.KummerCompactBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, line 557. Only ordinary local C³ convergence of the three
rescaled metrics on compact subsets is used. Extraction keeps both
the leading limits and the highest derivative bounds on one subsequence. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open MetricBounds
variable {c d : Tip → ℝ} {C : ℝ} {family : Set Geometry}

structure ThreeLimits (D : ℕ → Geometry) (c d : Tip → ℝ) (C : ℝ) : Prop where
  cap_pos : ∀ b, 0<c b
  cone_pos : ∀ b, 0<d b
  flat_pos : 0<C
  cap : ∀ b i, CompactC3 univ
    (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i)) (scaledCap (c b))
  flat : CompactC3 Exterior.domain (fun n => (D n).flat) (FlatCone.flatMetric C)
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      CompactC3 punctured (zoom r (fun n => (D (φ n)).cone b)) (FlatCone.flatMetric (d b))

theorem ThreeLimits.models (L : ThreeLimits D c d C) (shr : Shrinking D) : Limits D c d C :=
  ⟨L.cap_pos,L.cone_pos,L.flat_pos,
    fun b => compact_cap (P:=fun n => (D n).scale)
      (m:=fun n => (D n).cap b) shr.ratio (L.cap b),
    compact_flat L.flat,fun b φ hm r hr rp ht => compact_flat (L.cone b φ hm r hr rp ht)⟩

theorem ThreeLimits.third (L : ThreeLimits D c d C) : ScaledThird D :=
  ⟨fun b i => cap_third (L.cap b i),flat_third Exterior.domain_open L.flat,
    fun b φ hm r hr rp ht => flat_third punctured_open (L.cone b φ hm r hr rp ht)⟩

def CompactModels (family : Set Geometry) : Prop :=
  ∀ D : ℕ → Geometry, (∀ n, D n ∈ family) → Shrinking D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c d C, ThreeLimits (D ∘ φ) c d C

def HessianModels (family : Set Geometry) (α : ℝ) : Prop :=
  ∀ D : ℕ → Geometry, (∀ n, D n ∈ family) → Shrinking D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c d C, Limits (D ∘ φ) c d C ∧ ScaledHessians (D ∘ φ) α

theorem CompactModels.hessians (H : CompactModels family) (hb : α≤1) :
    HessianModels family α := by
  intro A mem shr
  obtain ⟨φ,hm,a,b,t,L⟩ := H A mem shr
  exact ⟨φ,hm,a,b,t,L.models (shr.subseq hm),L.third.hessians hb⟩

end Physical
end Ricci5.Kummer.Concentration
