import Ricci5.KummerB2Flux
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Euclidean integration of a compactly supported divergence -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

open MeasureTheory

theorem partial_integrable {f : X → ℝ} (a : ContDiff ℝ 1 f)
    (b : HasCompactSupport f) (i) : Integrable (D f i) volume := by
  have d : Continuous (D f i) := (a.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply d.integrable_of_hasCompactSupport
  apply (b.fderiv ℝ).mono
  intro y h
  contrapose! h
  simp only [Function.mem_support,not_not] at h ⊢
  rw [partialDeriv,h]
  rfl

theorem integral_partial {f : X → ℝ} (a : ContDiff ℝ 1 f)
    (b : HasCompactSupport f) (i) : ∫ y, D f i y = 0 := by
  have d := partial_integrable a b i
  have s := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ => (1:ℝ)) (g:=f) (v:=Pi.single i 1)
    (by simp) (by simpa only [one_mul] using! d)
    (by simpa only [one_mul] using! a.continuous.integrable_of_hasCompactSupport b)
    (fun y _ => differentiableAt_const _) (fun y _ => a.differentiable (by norm_num) y)
  simpa using! s

theorem integral_divergence {W : X → X} {R : ℝ}
    (a : ∀ y ∈ ball (0:X) R, RegularAt g y)
    (b : ∀ y ∈ ball (0:X) R, ContDiffAt ℝ 1 W y)
    (c : ∀ y ∉ closedBall (0:X) (R/2), W y = 0)
    (hR : 0 < R) :
    ∫ y in ball (0:X) R, vectorDiv g W y * density g y = 0 := by
  let f := fun (i : IX) (y : X) => density g y * W y i
  have z i y (hy : y ∉ closedBall (0:X) (R/2)) : f i y = 0 := by simp [f,c y hy]
  have o i y (hy : y ∉ ball (0:X) R) : f i =ᶠ[𝓝 y] fun _ => 0 :=
    eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds
      (show y ∈ (closedBall (0:X) (R/2))ᶜ from
        fun k => hy (closedBall_subset_ball (half_lt_self hR) k))) fun _ k => z i _ k
  have d i : ContDiff ℝ 1 (f i) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball (0:X) R
    · exact ((density_smooth (a y hy)).of_le (by norm_num)).mul (contDiffAt_pi.mp (b y hy) i)
    exact contDiffAt_const.congr_of_eventuallyEq (o i y hy)
  have s i : HasCompactSupport (f i) := HasCompactSupport.intro (isCompact_closedBall _ _) (z i)
  calc
    _ = ∫ y in ball (0:X) R, ∑ k, D (f k) k y :=
      setIntegral_congr_fun measurableSet_ball fun y hy => divergence_density (a y hy) (b y hy)
    _ = ∫ y, ∑ k, D (f k) k y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact Finset.sum_eq_zero fun k _ => by rw [partial_germ_eq (o k y hy)]; simp
    _ = 0 := by
      rw [integral_finsetSum _ (fun k _ => partial_integrable (d k) (s k) k)]
      exact Finset.sum_eq_zero fun k _ => integral_partial (d k) (s k) k

end Local
end Ricci5.Kummer.AxialGauge
