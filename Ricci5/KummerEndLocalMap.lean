import Ricci5.KummerEndLocalRegion
import Ricci5.KummerRelabelNatural
import Ricci5.KummerRelabelAxis
import Ricci5.KummerFrozenSolve

/-! # The genuine product chart and its vertical vectors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.EndLocal

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude)
open Kummer.Residual
open ALE (Spin fromEuler)
open EguchiHanson EguchiHanson.AngularForms
open BoltFrame (material point)
variable [FlatShape] {v : Spin} {x y z : Space4} {a r t T S α : ℝ}

open Kummer.AxisHeat ProductAtlas Parametrix AtlasHeat
open HeatGauge (eu)
open CapRead (site record)
variable {b : Tip} {U F : Tensor} {c : Arc} {f : BaseMetric.Path}
  {s : Collar.Fits S} {u : Space Space4} {W : J → Field}

def split : Space Space4 ≃L[ℝ] Space5 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr BoltFrame.encode.symm).trans BaseMetric.tangent

def coords (x : Space4) (r : ℝ) := flat (point false x,r)
def chartMap (u : Space Space4) : Space5 := eu.symm (coords u.2 u.1)
def vector (x y : Space4) : E := CapRead.embed (fderiv ℝ (point false) x y)

omit [FlatShape] in
theorem point_smooth (h : x ∈ chart 0) : ContDiffAt ℝ ∞ (point false) x :=
  BoltFrame.smooth_point (BoltFrame.den_pos h false).ne'

omit [FlatShape] in
theorem smooth (h : x ∈ chart 0) (r : ℝ) : ContDiffAt ℝ 3 chartMap (r,x) :=
  BaseMetric.tangent.contDiff.contDiffAt.comp (r,x)
    (contDiffAt_fst.prodMk (((point_smooth h).of_le (by simp)).comp _ contDiffAt_snd))

omit [FlatShape] in
theorem jac (h : x ∈ chart 0) (r : ℝ) (u : Space Space4) :
    fderiv ℝ chartMap (r,x) u =
      BaseMetric.tangent (u.1,fderiv ℝ (point false) x u.2) := by
  have e := ((point_smooth h).differentiableAt (by simp)).hasFDerivAt.comp
    (r,x) (ContinuousLinearMap.snd ℝ ℝ Space4).hasFDerivAt
  have q := (ContinuousLinearMap.fst ℝ ℝ Space4).hasFDerivAt.prodMk e
  exact DFunLike.congr_fun (BaseMetric.tangent.hasFDerivAt.comp (r,x) q).fderiv u

theorem inj (k : Mark.Band v) (h : x ∈ chart 0) (r : ℝ) :
    Function.Injective (fderiv ℝ chartMap (r,x)) := by
  intro y z e
  rw [jac h,jac h] at e
  obtain ⟨l,m⟩ := Prod.mk.inj (BaseMetric.tangent.injective e)
  exact Prod.ext l (tangent_inj k h m)

omit [FlatShape] in
theorem vert (h : x ∈ chart 0) (r : ℝ) (y : Space4) :
    fderiv ℝ chartMap (r,x) (up y) = eu.symm (vector x y) := by
  rw [jac h]
  rfl

end Ricci5.EndLocal
