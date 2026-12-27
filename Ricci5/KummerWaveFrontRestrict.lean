import Ricci5.KummerWaveFrontTests

/-! # Locality of the open equation under zero extension and restriction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.WaveFront

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

open Pond (trim trim_eq inside)

theorem field_trim (U : Tensor) (m : t ∈ Icc 0 a.T) (b : Tip) :
    CapRead.field patch b (trim L U) t = CapRead.field patch b U t := by
  funext u j p
  simp only [CapRead.field,CapRead.get,trim_eq U a m]

theorem feedback_trim (U : Tensor) (m : t ∈ Icc 0 a.T) (b : Tip) :
    feedback L l X (trim L U) b t y = feedback L l X U b t y := by
  have e : CapRead.slope (CapRead.field patch b (trim L U)) t =
      CapRead.slope (CapRead.field patch b U) t := by
    funext u i p
    simp only [CapRead.slope,field_trim U m]
  simp only [feedback,e,field_trim U m]

theorem slice_trim (U : Tensor) (m : t ∈ Icc 0 a.T) (A : Site) :
    ProductAtlas.field (A.take (trim L U)) t = ProductAtlas.field (A.take U) t := by
  funext x
  apply congrArg build
  funext j
  simp only [live,Site.take,trim_eq U a m]

theorem clock_trim (U : Tensor) (m : t ∈ Icc 0 a.T) (A : Site) (x : E) :
    timeRate a.T (A.take (trim L U)) (t,x) = timeRate a.T (A.take U) (t,x) := by
  funext j
  unfold timeRate rate
  apply Filter.EventuallyEq.derivWithin_eq
  · filter_upwards [self_mem_nhdsWithin] with r (h : r ∈ Icc 0 a.T)
    simp only [Site.take,trim_eq U a h]
  simp only [Site.take,trim_eq U a m]

theorem left_trim (U : Tensor) (m : t ∈ Ioo 0 a.T) (A : Site) (P : FiveManifold) :
    left L l X (trim L U) A t P = left L l X U A t P := by
  have k : t ∈ Ioo 0 (duration L) := ⟨m.1,m.2.trans a.bound⟩
  have v := Ioo_subset_Icc_self m
  simp only [left,same_action k m,feedback_trim U v]
  simp only [ProductAtlas.action,ProductAtlas.heat,
    layer,slice_trim U v,clock_trim U v]

end Ricci5.WaveFront
