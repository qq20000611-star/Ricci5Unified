import Ricci5.KummerB3ActualPeriod
import Ricci5.KummerB3Strip

/-! # Material germs obtained from the metric, in a fixed marking -/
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
  [TopologicalSpace X] {m : Marking μ H ι κ}

variable [CompleteSpace H]

/-- Data at one fibre. The two scalar parameter germs are the actual
marked periods in transported coordinates. No family of representatives
away from the centre and no period derivatives have to be provided. -/
structure MarkedFibre (μ : Measure X) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (p : Axial → Matrix ι κ ℝ) (z : Axial)
    (i : ι) (β : κ → ℝ) (c d : ℝ) (u : X → Point) (Z : X → Test) where
  m : Marking μ H ι κ
  Q : Cohomology m
  test : Testing m u Z i β
  dz : MetricPath m.F
  dt : MetricPath m.F
  alongZ : ∀ᶠ t in 𝓝 0, (Q.read (dz.G t)).coord = p (t+z.1,z.2)
  alongT : ∀ᶠ t in 𝓝 0, (Q.read (dt.G t)).coord = p (z.1,t+z.2)
  axial : AxialJet (Q.path dz)
  phase : Phase μ u Z
  coeff : ∀ x, (u x).m.c = c
  drift : ∀ x, (u x).a.d₀ = d
  z₁ : ∀ x, dz.U 0 x = pull (test.E x) (u x).m.S
  z₂ : ∀ x, dz.W x = pull (test.E x) ((u x).m.dS 0)
  time : ∀ x, dt.U 0 x = pull (test.E x) (u x).m.T
  regular : Continuous (fun x => (Z x).eval (u x).m (.of (u x).residual))

def MarkedFibre.fibre {p : Axial → Matrix ι κ ℝ} {z : Axial} {i : ι} {β : κ → ℝ}
    {c d : ℝ} {u : X → Point} {Z : X → Test} (b : MarkedFibre μ H p z i β c d u Z) :
    Fibre μ H p z i β c d u Z :=
  ⟨b.m,b.test,b.Q.path b.dz,b.Q.path b.dt,b.alongZ,b.alongT,b.axial,b.phase,b.coeff,b.drift,
    b.z₁,b.z₂,b.time,b.regular⟩

variable {Ω : Type*} {a : Central Ω X} {i : ι} {β : κ → ℝ}
  {p : Axial → Matrix ι κ ℝ} {z : Ω → Axial} {c d : Ω → ℝ}
  {u : Ω → X → Point} {Z : Ω → X → Test}

structure MarkedStrip (a : Central Ω X) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (p : Axial → Matrix ι κ ℝ) (z : Ω → Axial)
    (i : ι) (β : κ → ℝ) (c d : Ω → ℝ) (u : Ω → X → Point) (Z : Ω → X → Test) where
  point : ∀ n, MarkedFibre (a.μ n) H p (z n) i β (c n) (d n) (u n) (Z n)
  data : Data a.domain (fun nx => u nx.1 nx.2)
  test : TestBound a.domain (fun nx => Z nx.1 nx.2)
  finite : ∀ n, IsFiniteMeasure (a.μ n)
  support : ∀ n, (a.μ n).IsOpenPosMeasure
  volume : ∃ V > 0, ∀ n, V ≤ (a.μ n).real univ
  compact : ∃ S, Chart S ∧ ∀ n, p (z n) ∈ S

def MarkedStrip.strip (b : MarkedStrip a H p z i β c d u Z) :
    Strip a H p z i β c d u Z :=
  ⟨fun n => (b.point n).fibre,b.data,b.test,b.finite,b.support,b.volume,b.compact⟩

end Ricci5.Kummer.Projection.Tensor

