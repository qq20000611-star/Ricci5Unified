import Ricci5.KummerSpatialHolder
import Ricci5.KummerCapLocalCoordinates
import Ricci5.KummerMixedPartial
import Ricci5.KummerRoughRowControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover the operator norm of a spatial derivative from the four
outer spatial partials, including oscillation at the same exponent. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Spatial Concentration

theorem mixed_spatial_source {F : ℝ × E → ℝ} {o : E} {b s α C w : ℝ}
    (l : List (Option I)) (hs : 0 < s) (hc : 0 ≤ C)
    (sm : ∀ x ∈ closedBall o s, ContDiffAt ℝ (⊤ : ℕ∞) F (b,x))
    (boxes : ∀ i : I, Box (closedBall o s) s α
      (fun x => w * mixD (some i :: l) F (b,x)) C) :
    DerivativeBound (fun x => w * mixD l F (b,x)) o s α (4 * (C + C / s^α)) := by
  let f (x : E) := w * mixD l F (b,x)
  let L : E →L[ℝ] (ℝ × E) := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have der (x) (hx : x ∈ closedBall o s) :
      HasFDerivAt f (w • (fderiv ℝ (mixD l F) (b,x)).comp L) x := by
    have pair : HasFDerivAt (fun y : E => (b,y)) L x :=
      (hasFDerivAt_const (𝕜:=ℝ) b x).prodMk (hasFDerivAt_id x)
    have d := ((mixD_smooth (sm x hx) l).differentiableAt (by simp)).hasFDerivAt
    exact (d.comp x pair).const_smul w
  have axis (x) (hx : x ∈ closedBall o s) (i : I) :
      fderiv ℝ f x (Pi.single i 1) = w * mixD (some i :: l) F (b,x) := by
    rw [(der x hx).fderiv]
    rfl
  have nn : 0 ≤ C / s^α := by positivity
  refine ⟨by positivity,fun x hx => (der x hx).differentiableAt,?_,?_⟩
  · intro x hx
    apply scalar_derivative_bound _ (add_nonneg hc nn)
    intro i
    rw [axis x hx]
    exact ((boxes i).sup x hx).trans (le_add_of_nonneg_right nn)
  · intro x hx y hy
    rw [mul_assoc]
    apply scalar_derivative_bound _ (mul_nonneg (add_nonneg hc nn) (Real.rpow_nonneg dist_nonneg _))
    intro i
    change |fderiv ℝ f x (Pi.single i 1) - fderiv ℝ f y (Pi.single i 1)| ≤ _
    rw [axis x hx,axis y hy,dist_eq_norm]
    exact ((boxes i).holder hs x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (Real.rpow_nonneg (norm_nonneg _) _))

end Ricci5.Kummer.RealGeometry
