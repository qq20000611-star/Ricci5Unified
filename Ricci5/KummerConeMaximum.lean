import Ricci5.FirstKind
import Ricci5.MetricScaling
import Ricci5.HopfCap
import Mathlib.Analysis.Calculus.DerivativeTest

/-! The coordinate Laplacian of a C² scalar on the Euclidean cone is
nonpositive at a local maximum. The coordinates use the flat coframe. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.FlatCone
open Hopf
local notation "D" => LocalMetric.partialDeriv

def lap (f : Source → ℝ) (x : Source) : ℝ := ∑ i, D (D f i) i x

def axis (x : Source) (i : Fin 4) (t : ℝ) : Source := x+t • (Pi.single i 1 : Source)

@[simp] theorem axis_zero (x : Source) (i : Fin 4) : axis x i 0=x := by simp [axis]

theorem hasDerivAt_axis (x : Source) (i : Fin 4) (t : ℝ) :
    HasDerivAt (axis x i) (Pi.single i 1) t := by
  unfold axis
  simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const (Pi.single i 1 : Source)).const_add x)

theorem axis_deriv {f : Source → ℝ} (x : Source) (i : Fin 4) (t : ℝ)
    (hf : DifferentiableAt ℝ f (axis x i t)) :
    HasDerivAt (f ∘ axis x i) (D f i (axis x i t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_axis x i t)

theorem axis_second {f : Source → ℝ} {x : Source} (hf : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    deriv (deriv (f ∘ axis x i)) 0=D (D f i) i x := by
  have hl : Tendsto (axis x i) (𝓝 0) (𝓝 x) := by
    simpa using (hasDerivAt_axis x i 0).continuousAt.tendsto
  have he : deriv (f ∘ axis x i) =ᶠ[𝓝 0] (D f i ∘ axis x i) := by
    filter_upwards [hl.eventually (hf.eventually (by norm_num))] with t ht
    exact (axis_deriv x i t (ht.differentiableAt (by norm_num))).deriv
  rw [he.deriv_eq]
  simpa using (axis_deriv x i 0 (by simpa using SpatialJet.partial_differentiable hf i)).deriv

theorem line_second_nonpos {g : ℝ → ℝ} {t : ℝ} (hm : IsLocalMax g t)
    (hc : ContinuousAt g t) : deriv (deriv g) t ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 t] (fun _ => g t) := by
    filter_upwards [show ∀ᶠ y in 𝓝 t, g y ≤ g t from hm,
      show ∀ᶠ y in 𝓝 t, g t ≤ g y from hn] with y h₁ h₂
    exact le_antisymm h₁ h₂
  have hz := (he.deriv (𝕜 := ℝ)).deriv_eq (𝕜 := ℝ)
  simp at hz
  linarith

theorem lap_nonpos_at_max {f : Source → ℝ} {x : Source} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) : lap f x ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  rw [← axis_second hf i]
  have hm' : IsLocalMax f (axis x i 0) := by simpa using hm
  exact line_second_nonpos (hm'.comp_continuous (hasDerivAt_axis x i 0).continuousAt)
    ((by simpa using hf.continuousAt : ContinuousAt f (axis x i 0)).comp
      (hasDerivAt_axis x i 0).continuousAt)

theorem lap_add {f g : Source → ℝ} {x : Source}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap (fun y => f y+g y) x=lap f x+lap g x := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (SpatialJet.second i i).eval_add hf hg

theorem lap_scale (c : ℝ) (f : Source → ℝ) (x : Source) :
    lap (fun y => c*f y) x=c*lap f x := by
  unfold lap
  simp_rw [show ∀ i : Fin 4, D (fun y => c*f y) i = fun y => c*D f i y from
    fun i => funext (LocalMetric.partial_scale c f i)]
  simp only [LocalMetric.partial_scale,Finset.mul_sum]

@[simp] theorem lap_const (c : ℝ) (x : Source) : lap (fun _ => c) x=0 := by
  have h (i : Fin 4) : D (fun _ : Source => c) i = fun _ => 0 := by
    funext y; simp [LocalMetric.partialDeriv]
  unfold lap
  simp_rw [h]
  simp [LocalMetric.partialDeriv]

end Ricci5.Kummer.FlatCone
