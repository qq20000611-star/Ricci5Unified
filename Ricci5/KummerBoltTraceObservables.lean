import Ricci5.KummerBoltTraceOverlap
import Ricci5.KummerBoltTraceTime

/-! # Trace and axis contraction as scalar observations of the tensor -/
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

def tr (V : ALE.Spin) (U : Bool → J → Field) : Quantity :=
  fun t z i p => CovariantScalar.trace frame (B V) (tensor (U i) t) (chart z p)
def sq (V : ALE.Spin) (U : Bool → J → Field) : Quantity :=
  fun t z i p => CovariantScalar.normSq (B V) (tensor (U i) t) axis (chart z p)

theorem view_tr (V : ALE.Spin) (U : Bool → J → Field) (d : Bool) (t : ℝ) :
    BoltHeat.view (tr V U) t d = CovariantScalar.trace frame (B V) (tensor (U d) t) := by
  funext w
  simp [BoltHeat.view,tr,chart]

theorem view_sq (V : ALE.Spin) (U : Bool → J → Field) (d : Bool) (t : ℝ) :
    BoltHeat.view (sq V U) t d = CovariantScalar.normSq (B V) (tensor (U d) t) axis := by
  funext w
  simp [BoltHeat.view,sq,chart]

variable (k : Model V T M U)
include k

theorem tr_glue (a : t < T) (u : ℝ) : Compatible (tr V U t u) := by
  intro d p h
  obtain ⟨L,_,e,q⟩ := transition k a u d h
  exact (CovariantScalar.invariant (L:=L) (A:=tensor (U d) t (chart u p))
    (C:=tensor (U (!d)) t (chart u (affineChange p)))
    (regular k.band (chart u p)).metric (regular k.band (chart u (affineChange p))).metric
    e q frame).symm

theorem sq_glue (a : t < T) (u : ℝ) : Compatible (sq V U t u) := by
  intro d p h
  obtain ⟨L,l,e,q⟩ := transition k a u d h
  exact (CovariantScalar.contracted (L:=L) (A:=tensor (U d) t (chart u p))
    (C:=tensor (U (!d)) t (chart u (affineChange p)))
    (regular k.band (chart u p)).metric (regular k.band (chart u (affineChange p))).metric
    e q l).symm

theorem dual : ContDiff ℝ 2 (B V) :=
  contDiff_iff_contDiffAt.mpr fun p => Spatial.reg_sharp (regular k.band p)

end Ricci5.BoltTrace
