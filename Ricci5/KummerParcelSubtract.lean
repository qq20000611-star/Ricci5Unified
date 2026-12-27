import Ricci5.KummerParcelDwindle
import Ricci5.KummerOffsetForce

/-! # The difference tensor in the actual cap and punctured coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Parcel

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}

open Tracking
open Spatial (unit)
variable {T α : ℝ} {D : ℕ → J → Field}

open CapLens (carry)

theorem raw_sub (q : RingAt a) (U V : Tensor) (z : Y) :
    live (raw q (U - V)) z = live (raw q U) z - live (raw q V) z := by
  cases q with
  | inl R => rw [show raw (Sum.inl R) = component from rfl,map_sub]; rfl
  | inr R =>
    change live (carry R.mass R.b R.d _) z = live (carry R.mass R.b R.d _) z -
      live (carry R.mass R.b R.d _) z
    rw [CapLens.carry_at,CapLens.carry_at,CapLens.carry_at,←map_sub]
    congr 1
    funext j
    simp only [live,CapLens.slice,Pi.sub_apply,map_sub]

theorem raw_zero (q : RingAt a) (z : Y) : live (raw q 0) z = 0 := by
  simpa using raw_sub q 0 0 z

theorem flat_sample (q : RingAt a) (z : Y) :
    (Canvas.sample (raw q 0) z).dilate (length q) = 0 := by
  have e : Canvas.sectionAt (raw q 0) z.1 (BaseMetric.height z.2) =
      fun _ => (0 : Form Canvas.Room) := by
    funext x
    rw [Canvas.sectionAt,raw_zero]
    apply ContinuousLinearMap.ext; intro i
    apply ContinuousLinearMap.ext; intro j
    simp [Canvas.decode_apply,ProductAtlas.value,ProductAtlas.sq,Spatial.form,
      Kummer.Residual.bundle_apply,Matrix.mulVec,dotProduct]
  unfold Canvas.sample Kummer.Residual.spatial
  rw [e]
  simp [Jet.dilate,Jet.val,Jet.d,Jet.dd]

theorem load_sub (q : RingAt a) (U V : Tensor) (z : Y) :
    load q (U-V) z = load q U z - load q V z := by
  rw [load,load,load,raw_sub,smul_sub]

end Ricci5.Parcel
