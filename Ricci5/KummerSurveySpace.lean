import Ricci5.KummerSurveyClock

/-! # The time derivative and tensor heat operator in moving windows -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Survey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
theorem rate_at (F : Field) (z : Y) :
    rate 1 (Puncture.window z F) (Puncture.mark z) = Puncture.tempo F z := by
  rw [←Puncture.tempo_eq (Puncture.marked z),Puncture.window,Puncture.slide_rate,
    Function.comp_apply,Puncture.middle]

theorem tempo (m : ((zoom t r x).act z).1 ∈ Ioo 0 T)
    (q : Smooth T F ((zoom t r x).act z)) (d : ℝ) :
    Puncture.tempo (inspect d t r x F) z = d*r^2 * rate T F ((zoom t r x).act z) := by
  rw [←rate_at,translate]
  have u := Lens.inspect_rate (z:=Puncture.mark z) (x:=x) (t:=origin t r z) (r:=r) (T:=1)
    (S:=T) (F:=F) (by rwa [shift]) ((maps m).filter_mono nhdsWithin_le_nhds)
    one_pos (Puncture.in_slab z) d
  rwa [shift] at u

theorem eval (H : Horizon.State) (U : J → Field) (z : Y) (j : J) :
    Horizon.eval H (fun i => Puncture.window z (U i)) j (Puncture.mark z) =
    Horizon.eval H U j z := by
  simp only [Horizon.eval,Puncture.window,Puncture.slide_rate,Puncture.slide_first,
    Function.comp_apply,Puncture.middle,Coeff.contract]
  rfl

end Ricci5.Survey
