import Ricci5.KummerB2Atlas
import Ricci5.KummerBundledMetric
import Ricci5.TensorPoissonSolvable

/-! # Smooth solvability on the marked K3

Transfer the compact tensor Poisson theorem to the fixed space of
one-forms. The zero kernel will follow from the uniform estimate. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

open Bundle Manifold MeasureTheory RealGeometry
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open Ricci5.TensorPoisson
variable [shape : FlatShape]
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

structure Realization (A : Atlas Ω ι V) where
  metric : Ω → SmoothRiemannianMetric realModel Resolved
  bundle : ∀ w, V ≃ₗ[ℝ] SmoothCcTensor (metric w) 0 1
  laplace : ∀ w v, bundle w (A.op w v) =
    rawTensorConnLapSmooth (I:=realModel) (metric w) 0 1 (bundle w v)

theorem Realization.bijective {A : Atlas Ω ι V} (T : Realization A)
    (w) (h : ∀ v, A.op w v = 0 → v = 0) : Function.Bijective (A.op w) := by
  have inj : Function.Injective (A.op w) := by
    intro v u eq
    exact sub_eq_zero.mp (h _ (by rw [map_sub,eq,sub_self]))
  have ker : KernelFree (T.metric w) 1 := by
    intro t ht
    obtain ⟨v,rfl⟩ := (T.bundle w).surjective t
    rw [← T.laplace] at ht
    rw [h v ((T.bundle w).map_eq_zero_iff.mp ht),map_zero]
  refine ⟨inj,?_⟩
  intro f
  obtain ⟨u,eq,_⟩ := covector_exists_unique (T.metric w) ker (T.bundle w f)
  obtain ⟨v,rfl⟩ := (T.bundle w).surjective u
  exact ⟨v,(T.bundle w).injective ((T.laplace w v).trans eq)⟩

end Ricci5.Kummer.AxialGauge
