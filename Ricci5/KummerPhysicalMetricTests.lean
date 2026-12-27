import Ricci5.KummerCapFields
import Ricci5.KummerOuterFields
import Ricci5.KummerConeFields

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, lines 563–567. After the physical equation and its global
normalizations are fixed, the only remaining local tests in the
weighted supremum argument are on the metric. -/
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

variable {c d : Tip → ℝ} {C : ℝ} {family : Set Geometry}

structure ScaledMetrics (D : ℕ → Geometry) (α : ℝ) : Prop where
  cap : ∀ b i, MetricCharts univ α
    (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i))
  flat : MetricCharts Exterior.domain α (fun n => (D n).flat)
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      MetricCharts punctured α (zoom r (fun n => (D (φ n)).cone b))

theorem ScaledMetrics.data (M : ScaledMetrics D α) (ha : 0≤α) (lo : 0<ν)
    (h : Shrinking D) (L : Limits D c d C)
    (prob : ∀ n, Problem (D n) ν α (u n) (f n) 1) (B : ∀ n, atWeight (D n) ν (u n) 1) :
    ScaledData D ν α u f := by
  have eq := fun n => (prob n).equation
  refine ⟨fun b i => assemble_fields ha (M.cap b i)
      (fun p _ => cap_values L h lo eq B b i p)
      (fun p _ => cap_fields ha prob h b i p),
    assemble_fields ha M.flat (fun _ hp => outer_values L h eq B hp)
      (fun _ hp => outer_fields ha prob h hp),?_⟩
  intro b φ hm r hr rp ht
  exact assemble_fields ha (M.cone b φ hm r hr rp ht)
    (fun _ hp => cone_values (D:=D ∘ φ) (u:=u ∘ φ) (f:=f ∘ φ)
      b hr rp ht (L.cone b φ hm r hr rp ht) (fun n => eq (φ n)) (fun n => B (φ n)) hp)
    (fun _ hp => cone_fields (D:=D ∘ φ) (u:=u ∘ φ) (f:=f ∘ φ)
      ha (fun n => prob (φ n)) (h.subseq hm) b hr rp ht hp)

def MetricTests (family : Set Geometry) (α : ℝ) : Prop :=
  ∀ D : ℕ → Geometry, (∀ n, D n ∈ family) → Shrinking D →
    ∀ c d C, Limits D c d C → ScaledMetrics D α

theorem MetricTests.physical (data : MetricTests family α) (ha : 0≤α) (lo : 0<ν) :
    PhysicalData family ν α :=
  fun D mem shr c d C L _ _ prob val =>
    (data D mem shr c d C L).data ha lo shr L prob val

theorem MetricTests.uniform (data : MetricTests family α) (ha : 0<α) (hb : α<1)
    (lo : 0<ν) (hi : ν<2) (models : MetricLimits family) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ D ∈ family, SmallScale D.scale ε →
      ∀ (u f : OneForm) (F : ℝ), Problem D ν α u f F → atWeight D ν u (C*F) :=
  (data.physical ha.le lo).uniform ha hb lo hi models

theorem MetricTests.no_kernel (data : MetricTests family α) (ha : 0<α) (hb : α<1)
    (lo : 0<ν) (hi : ν<2) (models : MetricLimits family) :
    ∃ ε : ℝ, 0<ε ∧ ∀ D ∈ family, SmallScale D.scale ε → ∀ u : OneForm,
      Equations D u 0 → SmoothInCharts u → (∃ B, atWeight D ν u B) → u = 0 :=
  (data.physical ha.le lo).no_kernel ha hb lo hi models

end Physical
end Ricci5.Kummer.Concentration
