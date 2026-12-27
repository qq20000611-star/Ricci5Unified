import Ricci5.KummerPhysicalScaledSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, lines 563–567. Local hypotheses in the physical, rescaled
coordinates use only the lifts of u and f. No separate equation, bound
on derivatives of u, or test in a new frame is required. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

structure ScaledData (D : ℕ → Geometry) (ν α : ℝ) (u f : ℕ → OneForm) : Prop where
  cap : ∀ b i, OriginalData univ α
    (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i))
    (fun n => realCap (D n).scale (-ν) (u n) b i)
    (fun n => realCap (D n).scale (-(ν+2)) (f n) b i)
  flat : OriginalData Exterior.domain α (fun n => (D n).flat)
    (fun n => onCover (u n)) (fun n => onCover (f n))
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      OriginalData punctured α (zoom r (fun n => (D (φ n)).cone b))
        (pull r ν (fun n => lifted (u (φ n)) b))
        (pull r (ν+2) (fun n => lifted (f (φ n)) b))

theorem ScaledData.inputs (data : ScaledData D ν α u f) (ha : 0<α)
    (shr : Shrinking D) (h : ∀ n, Equations (D n) (u n) (f n))
    (c d : Tip → ℝ) (C : ℝ) : Inputs D ν α u c d C := by
  refine ⟨fun b i => (data.cap b i).tests ha (fun p _ => cap_source h shr b i p) _,
    data.flat.tests ha (fun _ hp => outer_source h shr hp) _,?_⟩
  intro b φ hm r hr rp ht
  exact (data.cone b φ hm r hr rp ht).tests ha (fun _ hp =>
    cone_source (D:=D ∘ φ) (u:=u ∘ φ) (f:=f ∘ φ) (fun n => h (φ n)) b hr rp hp) _

def PhysicalData (family : Set Geometry) (ν α : ℝ) : Prop :=
  ∀ D : ℕ → Geometry, (∀ n, D n ∈ family) → Shrinking D →
    ∀ c d C, Limits D c d C → ∀ u f : ℕ → OneForm,
      (∀ n, Problem (D n) ν α (u n) (f n) 1) →
      (∀ n, atWeight (D n) ν (u n) 1) → ScaledData D ν α u f

variable {family : Set Geometry}

theorem PhysicalData.tests (h : PhysicalData family ν α) (ha : 0<α) :
    ChartInputs family ν α :=
  fun D mem shr c d C L u f prob val =>
    (h D mem shr c d C L u f prob val).inputs ha shr (fun n => (prob n).equation) c d C

theorem PhysicalData.uniform (data : PhysicalData family ν α) (ha : 0<α) (hb : α<1)
    (lo : 0<ν) (hi : ν<2) (models : MetricLimits family) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ D ∈ family, SmallScale D.scale ε →
      ∀ (u f : OneForm) (F : ℝ), Problem D ν α u f F → atWeight D ν u (C*F) :=
  (data.tests ha).uniform ha hb lo hi models

theorem PhysicalData.no_kernel (data : PhysicalData family ν α) (ha : 0<α) (hb : α<1)
    (lo : 0<ν) (hi : ν<2) (models : MetricLimits family) :
    ∃ ε : ℝ, 0<ε ∧ ∀ D ∈ family, SmallScale D.scale ε → ∀ u : OneForm,
      Equations D u 0 → SmoothInCharts u → (∃ B, atWeight D ν u B) → u = 0 :=
  (data.tests ha).no_kernel ha hb lo hi models

end Physical
end Ricci5.Kummer.Concentration
