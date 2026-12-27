import Ricci5.KummerBoltRateIntrinsic
import Ricci5.KummerCovariantScalarInvariance

/-! # Full tensor and product metric in a common linear space -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTrace

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model tensor axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value)
open AxisHeat (E Field Y)
open BoltRate (span mass)
open CovariantScalar (lap)
abbrev Tangent := Space Space4
variable {V : ALE.Spin} {U : Bool → J → Field} {A : J → Field}
    {p q₀ : C2} {d : Bool} {f : Quantity} {w x y : Tangent} {t u T M r : ℝ}

def frame := (standard 4).axial

theorem rank : (∑ i, frame.l i (frame.e i)) = 5 := by
  rw [Fintype.sum_option]
  change (1:ℝ) + ∑ i : Fin 4, Spatial.unit i i = 5
  norm_num [Spatial.unit]

def chart (u : ℝ) (p : C2) : Tangent := (u,encode p)

@[simp] theorem location (u : ℝ) (p : C2) : axes (chart u p) = ProductAtlas.flat (p,u) := by
  simp [axes,chart]

def coords : Tangent ≃L[ℝ] E := EndLocal.split.trans HeatGauge.eu

variable [FlatShape]
def G (V : ALE.Spin) := Relabel.cylinder (BoltFrame.metric V)
def B (V : ALE.Spin) := CovariantScalar.lift (BoltFrame.sharp V)
theorem regular (h : Mark.Band V) (w : Tangent) : Regular (G V) (B V) w :=
  CovariantScalar.geometry (BoltFrame.metric_regular h) w

theorem base (V : ALE.Spin) (w x y : Tangent) :
    G V w x y = value (BaseMetric.stack (Mark.affine V (encode.symm w.2))) (axes x) (axes y) := by
  rw [BaseMetric.value_stack (Mark.affine_symm _ _)]
  simp only [axes,BaseMetric.lateral,BaseMetric.height,ProductAtlas.flat.symm_apply_apply]
  change Residual.block 1 _ _ _ = _
  rw [block_apply,one_mul]
  rfl

theorem length (V : ALE.Spin) (u : ℝ) (p : C2) (x : Tangent) :
    G V (chart u p) x x = mass V p (axes x) := by
  rw [base,chart,encode.symm_apply_apply]
  rfl

theorem unit (V : ALE.Spin) (w : Tangent) : G V w axis axis = 1 := by
  change Residual.block 1 _ _ _ = _
  simp [block_apply]

end Ricci5.BoltTrace
