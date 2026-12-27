import Ricci5.InitialEntropy
import Ricci5.KernelSmoothing
import Ricci5.Reduction

/-! Appendix A7 with the initial Sobolev inequality and Perelman's dissipation
identity as geometric inputs. No later-time functional inequality or
pointwise kernel upper bound is part of the main theorem's premises. -/

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff
namespace Ricci5

def InitialSobolev {X : Type*} [MeasurableSpace X] (C : ℝ) (μ₀ : Measure X) (form : HeatForm X) :
    Prop := ∀ f, form.test 0 f → (∀ᵐ x ∂μ₀, 0 ≤ f x) → 0 < squareMass μ₀ f →
      0 ≤ form.dirichlet 0 f ∧ Integrable (fun x => f x ^ (10/3 : ℝ)) μ₀ ∧
      sobolevMoment μ₀ f ^ (3/5 : ℝ) ≤ C*(squareMass μ₀ f+form.dirichlet 0 f)

/-- v is the square root of the conjugate density with constant L² mass.
The dissipation integrand is written as a square with the density included.
Its geometric identification and the differential identity are required inputs. -/
structure WTransport {X : Type*} [MeasurableSpace X] (t τ : ℝ) (f : X → ℝ)
    (μ : ℝ → Measure X) (R : ℝ → X → ℝ) (form : HeatForm X) where
  v : ℝ → X → ℝ
  defect : ℝ → X → ℝ
  terminal : v t = f
  mass_preserved : ∀ s ∈ Icc 0 t, squareMass (μ s) (v s) = squareMass (μ t) f
  initial_admissible : form.test 0 (v 0)
  initial_test : HeatTest (μ 0) (R 0) (v 0)
  continuous_W : ContinuousOn
    (fun s => scaleW (μ s) (R s) (v s) (form.dirichlet s (v s)) (τ+t-s)) (Icc 0 t)
  dissipation_integrable : ∀ s ∈ Ioo 0 t, Integrable (fun x => defect s x ^ 2) (μ s)
  dissipation : ∀ s ∈ Ioo 0 t, HasDerivAt
    (fun u => scaleW (μ u) (R u) (v u) (form.dirichlet u (v u)) (τ+t-u))
    (2*(τ+t-s)*(∫ x, defect s x^2 ∂(μ s))) s

def PerelmanTransport {X : Type*} [MeasurableSpace X] (T : ℝ) (μ : ℝ → Measure X)
    (R : ℝ → X → ℝ) (form : HeatForm X) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ f, form.test t f → 0 < squareMass (μ t) f → ∀ τ ∈ Ioc (0:ℝ) 1,
    Nonempty (WTransport t τ f μ R form)

theorem uniformEntropy_of_transport {X : Type*} [MeasurableSpace X] {T C κ : ℝ}
    {μ : ℝ → Measure X} {R : ℝ → X → ℝ} {form : HeatForm X}
    (hC : 0 < C) (hκ : 0 ≤ κ) (hR₀ : ∀ x, -κ ≤ R 0 x)
    (initial : InitialSobolev C (μ 0) form) (transport : PerelmanTransport T μ R form) :
    UniformEntropy T (entropyAllowance T κ C) μ R form := by
  intro t ht f hadm he τ hτ
  obtain ⟨p⟩ := transport t ht f hadm he τ hτ
  let w (s : ℝ) := scaleW (μ s) (R s) (p.v s) (form.dirichlet s (p.v s)) (τ+t-s)
  have hmono : MonotoneOn w (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.continuous_W
    · rw [interior_Icc]
      exact fun u hu => (p.dissipation u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [show deriv w s = _ from (p.dissipation s hs).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hs.2, hτ.1]))
        (integral_nonneg fun x => sq_nonneg _)
  have hcompare := hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hp := p.mass_preserved 0 (left_mem_Icc.mpr ht.1)
  obtain ⟨hD, hi, hs⟩ := initial (p.v 0) p.initial_admissible p.initial_test.nonneg (by rwa [hp])
  have hinit := initial_W_lower (T := T) p.initial_test hC hD hκ hR₀
    (add_pos_of_pos_of_nonneg hτ.1 ht.1) (by linarith [hτ.2, ht.2]) hi hs
  dsimp [w] at hcompare
  rw [sub_zero, add_sub_cancel_right, p.terminal] at hcompare
  have hend := hinit.trans hcompare
  unfold scaleW at hend
  linarith only [hend]

/-- Curvature conclusion using ordinary Sobolev control only at time zero,
transport of W, and the ordinary/conjugate heat identities. -/
theorem curvature_conclusions_of_initial_sobolev {X Y Z : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Space5 X]
    [IsManifold 𝓘(ℝ, Space5) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {T C K M₀ : ℝ} {m : ℕ}
    (hT : 0 < T) (hC : 0 < C) (hK : 0 < K) (hm : 15 ≤ m) (g : ChartRicciFlow X T)
    (μ : ℝ → Measure X) (ν : Measure Z) [IsFiniteMeasure ν] (kernel : ℝ → ℝ → X → X → ℝ)
    (form : HeatForm X) (rep : HeatRepresentation T μ g.scalar g.ricciNorm kernel)
    (calculus : HeatKernelCalculus T μ g.scalar kernel form) (sob : InitialSobolev C (μ 0) form)
    (transport : PerelmanTransport T μ g.scalar form)
    (fibres : ∀ t ∈ Ico 0 T, FibreSlice Y Z (μ t) ν (g.ricciNorm t) K m)
    (initial : ∀ x, |g.scalar 0 x| ≤ M₀)
    (slice_continuous : ∀ t ∈ Ico 0 T, Continuous (g.riemannNorm t))
    (cap : ShrinkingCapData T g.riemannNorm) :
    CurvatureConclusion g (M₀ + 12*(heatUpperConstant T M₀ (entropyAllowance T M₀ C)) ^
      (1/3 : ℝ)*(sliceBound ν K) ^ (1/3 : ℝ)*T ^ (1/6 : ℝ)) := by
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  have hM₀ := (abs_nonneg _).trans (initial x₀)
  have entropy := uniformEntropy_of_transport hC hM₀ (fun x => (abs_le.mp (initial x)).1) sob transport
  exact curvature_conclusions_of_inputs hT (heatUpperConstant_pos _ _ _).le hK hm g μ ν kernel
    (calculus.forwardHeatData rep entropy hM₀ initial) fibres initial slice_continuous cap

end Ricci5
