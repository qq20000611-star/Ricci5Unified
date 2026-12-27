import Ricci5.KummerEndLocalChange
import Ricci5.KummerEndLocalEquation

/-! # Exact unwrapped polar evolution on the whole testing region -/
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

variable (h : Core S v x) (j : r ∈ c.map.target)
include h j

variable (p : CapRead.Regular T S α f U) (m : t ∈ Icc 0 T)
include p m

open Spatial (standard raw raiseRaw)
variable {I : Type} [Fintype I] (ξ : Kummer.Residual.Frame Space4 I)

theorem actual (s : Collar.Fits S) (e : Frozen.Strip.Evolves s T f F U) (b : Tip)
    (l : v = f t (Circle.exp r)) :
    (record f T S U b).interior ξ (t,r) x = TestZone.restrict S b F t r x := by
  subst v
  have k := p.family.band t (Circle.exp r)
  ext i n
  let y : Space4 := Spatial.unit i
  let z : Space4 := Spatial.unit n
  have w := read_here h j s b F t y z
  rw [taken h j s m e b] at w
  change _ = value (timeRate T ((site b false c).take U) (t,coords x r) -
    localLap s (f t (Circle.exp r)) b c U t x r) _ _ at w
  rw [value_sub,←time_eq h j p m,lap h j p m ξ s k] at w
  dsimp only [y,z] at w
  rw [Spatial.entry,Spatial.entry,Spatial.entry,Spatial.entry,sub_add_eq_sub_sub] at w
  exact w.symm

omit h j m in
theorem effective (s : Collar.Fits S) (e : Frozen.Strip.Evolves s T f F U)
    (l : ∀ t y, 256 * Mark.scale (f t y) < S) :
    TestZone.Effective ξ f T S F U := by
  intro b t m r x w
  obtain ⟨a,j⟩ := arc_at r
  exact actual (core (p.family.band _ _) (l t (Circle.exp r)) w) j p
    (Ioo_subset_Icc_self m) ξ s e b rfl

end Ricci5.EndLocal
