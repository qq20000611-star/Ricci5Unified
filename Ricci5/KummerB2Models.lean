import Ricci5.KummerB2Test
import Ricci5.KummerB2Transfer
import Ricci5.KummerPhysicalKernel
import Ricci5.KummerThreeLimits

/-! # Geometric hypotheses for the weighted estimate

The three identifications are changes of chart for arbitrary covectors.
An intermediate scale can take its own subsequence, and the flat multiple
can depend on the tip and the chosen subsequence. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical ChartCompactness
open FlatHodge hiding OneForm
open FlatCone.Blowup MetricBounds
variable [shape : FlatShape] {A : Atlas Ω ι V}

structure PhysicalAtlas (A : Atlas Ω ι V) where
  geom : Ω → Geometry
  form : Ω → V →ₗ[ℝ] OneForm
  faithful : ∀ w, Function.Injective (form w)
  realizes : ∀ w v, Equations (geom w) (form w v) (form w (A.op w v))
  point : Ω → ι → X → Resolved
  cover : ∀ w, Function.Surjective (fun i => point w i 0)
  finite : ∀ w v δ, ∃ B, atWeight (geom w) δ (form w v) B
  compare : ∀ δ r, r ∈ Ioo (0:ℝ) A.R → ∃ C ≥ 0,
    ∀ w i v x, x ∈ closedBall (0:X) r →
      let geo := geom w
      let z := Physical.size geo.scale δ geo.energy (form w v) (point w i x)
      ‖A.W δ w i v x‖ ≤ C*z ∧ z ≤ C*‖A.W δ w i v x‖

namespace PhysicalAtlas
variable (H : PhysicalAtlas A)

def a (w : Ω) := (H.geom w).scale.a

def weight (w : Ω) (δ : ℝ) (v : V) :=
  Physical.size (H.geom w).scale δ (H.geom w).energy (H.form w v)

def weighted (w : Ω) (δ : ℝ) (v : V) (B : ℝ) :=
  atWeight (H.geom w) δ (H.form w v) B

def base (A : Atlas Ω ι V) (ν : ℝ) (τ : ℕ → Ω) (n : ℕ) (i : ι) (v : V) :=
  A.W ν (τ n) i v

structure Ends (ν : ℝ) (τ : ℕ → Ω) (c : Tip → ℝ) (C : ℝ) : Prop where
  cap_pos : ∀ b, 0 < c b
  flat_pos : 0 < C
  cap : ∀ b i, CompactC3 univ
    (fun n => CapBlowup.rescale (H.geom (τ n)).scale ((H.geom (τ n)).cap b i)) (scaledCap (c b))
  flat : CompactC3 Exterior.domain (fun n => (H.geom (τ n)).flat) (FlatCone.flatMetric C)
  cap_map : ∀ b i, Identified (A.R/2) (base A ν τ) univ
    (fun n v => realCap (H.geom (τ n)).scale (-ν) (H.form (τ n) v) b i)
  flat_map : Identified (A.R/2) (base A ν τ) Exterior.domain (fun n v => onCover (H.form (τ n) v))

structure Neck (ν : ℝ) (τ : ℕ → Ω) (b : Tip) (r : ℕ → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  cone : CompactC3 punctured (zoom r (fun n => (H.geom (τ n)).cone b)) (FlatCone.flatMetric d)
  chart : Identified (A.R/2) (base A ν τ) punctured
    (fun n v => pull r ν (fun j => lifted (H.form (τ j) v) b) n)

/-- Only ordinary local limits and the uniform comparisons of scale charts
are used. No convergence of unknown solutions is part of this condition. -/
structure Models : Prop where
  cutoff : ∀ τ : ℕ → Ω, Tendsto (H.a ∘ τ) atTop (𝓝 0) → Shrinking (H.geom ∘ τ)
  ends : ∀ ν ∈ Ioo (0:ℝ) 2, ∀ τ : ℕ → Ω, Shrinking (H.geom ∘ τ) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c C, H.Ends ν (τ ∘ φ) c C
  neck : ∀ ν ∈ Ioo (0:ℝ) 2, ∀ τ : ℕ → Ω, Shrinking (H.geom ∘ τ) →
    ∀ (b : Tip) (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n,0 < r n) →
    Tendsto (fun n => H.a (τ n)/r n) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d, H.Neck ν (τ ∘ φ) b (r ∘ φ) d

end PhysicalAtlas
end Ricci5.Kummer.AxialGauge
