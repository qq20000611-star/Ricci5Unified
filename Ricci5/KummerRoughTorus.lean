import Ricci5.KummerRoughFlat
import Ricci5.KummerRoughRigidity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, line 567. The lifted covector is odd under inversion.
The equation used here is the connection Laplacian, with no first-order
Hodge equation imposed. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone

open Ricci5.LocalMetric.ShiftedSlice

def translatedOne (b : Torus → Source) (x : Torus) (v : Source) :=
  b (x+wrap v)

/-- The inverse physical length exponent ν is positive.
Here mass is the square of the Euclidean radius. -/
theorem torus_rough_zero {c ν : ℝ} (hc : 0<c) (lo : 0<ν) (hi : ν<2)
    {b : Torus → Source}
    (s : ∀ x v, x+wrap v∈regularPart → ∀ j,
      ContDiffAt ℝ 2 (fun y => translatedOne b x y j) v)
    (d : ∀ x v, x+wrap v∈regularPart → ∀ j,
      roughOne (flatMetric c) (translatedOne b x) v j=0)
    (w : ∀ i : Tip, ∃ C : ℝ, ∀ᶠ v in 𝓝 (0:Source), v≠0 →
      ‖translatedOne b (halfPeriod i) v‖≤C*mass v^((-ν)/2))
    (odd : ∀ x∈regularPart, b (-x)= -b x) {x : Torus} (hx : x∈regularPart) : b x=0 := by
  funext j
  let f := fun x => b x j
  have h : HarmonicOff f := by
    refine ⟨fun y v hy => s y v hy j,?_⟩
    intro y v hv
    exact (mul_eq_zero.mp ((rough_flat hc (translatedOne b y) v j).symm.trans
      (d y v hv j))).resolve_left (inv_ne_zero hc.ne')
  have a : TipBound f (-ν) := by
    intro i
    obtain ⟨C,hC⟩ := w i
    refine ⟨C,?_⟩
    filter_upwards [hC] with v hv
    intro vn
    have r := norm_le_pi_norm (translatedOne b (halfPeriod i) v) j
    rw [Real.norm_eq_abs] at r
    exact (le_abs_self _).trans (r.trans (hv vn))
  exact h.odd_zero a (by linarith) (by linarith) (fun y hy => congrFun (odd y hy) j) hx

theorem punctured_cone_rough_zero {c ν : ℝ} (hc : 0<c) (lo : 0<ν) (hi : ν<2)
    {b : Source → Source}
    (s : ∀ x, x≠0 → ∀ j, ContDiffAt ℝ 2 (fun y => b y j) x)
    (d : ∀ x, x≠0 → ∀ j, roughOne (flatMetric c) b x j=0)
    {C : ℝ} (w : ∀ x, x≠0 → ‖b x‖≤C*mass x^((-ν)/2))
    {x : Source} (hx : x≠0) : b x=0 := by
  refine cone_rough_zero (δ:=-ν) hc (by linarith) (by linarith)
    (fun j y hy => s y hy j) d ?_ hx
  intro j
  refine ⟨C,fun y hy => ?_⟩
  simpa only [Real.norm_eq_abs] using! (norm_le_pi_norm (b y) j).trans (w y hy)

end Ricci5.Kummer.FlatHodge
