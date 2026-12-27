import Ricci5.KummerBoltTraceGeometry

/-! # Differentiation of the full tensor in the pointwise product coordinates -/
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

def raw (g : Fibre) : Form Tangent := Relabel.twist EndLocal.split (ProductAtlas.build g)

theorem val (g : Fibre) (x y : Tangent) : raw g x y = value g (axes x) (axes y) := by
  change ProductAtlas.build _ _ _ = ProductAtlas.build _ (HeatGauge.eu.symm (HeatGauge.eu
    (EndLocal.split x))) (HeatGauge.eu.symm (HeatGauge.eu (EndLocal.split y)))
  rw [HeatGauge.eu.symm_apply_apply,HeatGauge.eu.symm_apply_apply]

def form : Fibre →L[ℝ] Form Tangent :=
  bundle raw
    (by
      intro a b; apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
      rw [add_apply,add_apply,val,val,val]
      simp [ProductAtlas.value_sum,add_mul,mul_add,Finset.sum_add_distrib])
    (by
      intro r a; apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
      rw [smul_apply,smul_apply,smul_eq_mul,val,val]
      simp only [ProductAtlas.value_sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem evaluate (g : Fibre) (x y : Tangent) :
    form g x y = value g (axes x) (axes y) := by
  change ProductAtlas.build _ _ _ = ProductAtlas.build _ (HeatGauge.eu.symm (HeatGauge.eu
    (EndLocal.split x))) (HeatGauge.eu.symm (HeatGauge.eu (EndLocal.split y)))
  rw [HeatGauge.eu.symm_apply_apply,HeatGauge.eu.symm_apply_apply]

theorem at_chart (A : J → Field) (t u : ℝ) (p : C2) :
    tensor A t (chart u p) = form (live A (place t u p)) := by
  apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
  rw [CapLimit.tensor_at,location,evaluate]; rfl

variable [FlatShape] (k : Model V T M U)
include k

theorem rate (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    HasDerivAt (fun r => tensor (U d) r (chart u p))
      (form (AxialRate.velocity (U d) (place t u p))) t :=
  (form.hasFDerivAt.comp_hasDerivAt t (k.dt a u d p)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => at_chart _ _ _ _)

end Ricci5.BoltTrace
