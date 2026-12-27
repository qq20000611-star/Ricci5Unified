import Ricci5.KummerBoltTraceGeometry

/-! # The derivative of an affine transition is an isometry fixing the axis -/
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
variable {V : ALE.Spin} {U : Bool → J → Field} {A : J → Field}
    {p q₀ : C2} {d : Bool} {f : Quantity} {w x y : Tangent} {t u T M r : ℝ}

variable [FlatShape]

def linear (p : C2) : Tangent →L[ℝ] Tangent :=
  coords.symm.toContinuousLinearMap.comp ((CapLimit.jac p).comp coords.toContinuousLinearMap)

omit [FlatShape] in
theorem linear_at (p : C2) (x : Tangent) :
    axes (linear p x) = CapLimit.jac p (axes x) := coords.apply_symm_apply _

omit [FlatShape] in
theorem fix (p : C2) : linear p axis = axis := by
  apply coords.injective
  change axes (linear p axis) = axes axis
  rw [linear_at,CapLimit.jac,Reframe.apply_lift]
  simp [axes,axis,BaseMetric.lateral,BaseMetric.height]

theorem isometry (h : Mark.Band V) (m : p.1 ≠ 0) (u : ℝ) (x y : Tangent) :
    G V (chart u p) x y =
      G V (chart u (affineChange p)) (linear p x) (linear p y) := by
  let K := (G V (chart u (affineChange p))).bilinearComp (linear p) (linear p)
  have a : Mark.Symm K := fun i j => (regular h (chart u (affineChange p))).sym.self_of_nhds (linear p i) (linear p j)
  have b : Mark.Symm (G V (chart u p)) := (regular h (chart u p)).sym.self_of_nhds
  have j : G V (chart u p) = K := by
    apply b.ext a
    intro y
    rw [length]
    change _ = G V (chart u (affineChange p)) (linear p y) (linear p y)
    rw [length,linear_at,BoltRate.change m]
  rw [j]
  rfl

theorem transition (k : Model V T M U) (a : t < T) (u : ℝ) (d : Bool) (m : p.1 ≠ 0) :
    ∃ L : Tangent ≃L[ℝ] Tangent, L axis = axis ∧
      (∀ x y, G V (chart u p) x y = G V (chart u (affineChange p)) (L x) (L y)) ∧
      ∀ x y, tensor (U d) t (chart u p) x y =
        tensor (U (!d)) t (chart u (affineChange p)) (L x) (L y) := by
  have b : Function.Injective (linear p) := by
    intro x y e
    by_contra q
    have l := (regular k.band (chart u p)).pos _ (sub_ne_zero.mpr q)
    rw [isometry k.band m,map_sub,e,sub_self,map_zero] at l
    exact lt_irrefl _ l
  refine ⟨Spatial.equiv _ b,fix p,isometry k.band m u,?_⟩
  intro x y
  rw [CapLimit.tensor_at,CapLimit.tensor_at,location,location]
  change value (live _ (place t u p)) (axes x) (axes y) = _
  rw [k.compatible a u d p m,
    ProductAtlas.assign_value,←linear_at,←linear_at]
  rfl

end Ricci5.BoltTrace
