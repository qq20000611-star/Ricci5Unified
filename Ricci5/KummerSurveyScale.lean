import Ricci5.KummerSurveySpace

/-! # Exact scaling of the time-dependent tensor equation -/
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
theorem scale (m : ((zoom t r x).act z).1 ∈ Ioo 0 T)
    (h : ∀ j, Smooth T (U j) ((zoom t r x).act z))
    {W : J → Field} (k : ∀ j, Smooth T (W j) ((zoom t r x).act z)) (d : ℝ) (j : J) :
    Horizon.eval (CapLens.data (inspectAll 1 (origin t r z) r x W) (Puncture.mark z))
      (inspectAll d t r x U) j z =
      d*r^2 * ProductAtlas.heat T U (layer W) (ProductAtlas.raise W) ((zoom t r x).act z) j := by
  have b : (zoom (origin t r z) r x).Inside 1 T (Puncture.mark z) :=
    (maps m).filter_mono nhdsWithin_le_nhds
  rw [←shift] at h k
  have l : (fun i => Puncture.window z (inspectAll d t r x U i)) =
      inspectAll d (origin t r z) r x U := funext fun i => translate d t r x (U i) z
  rw [←eval,l]
  let A := inspectAll 1 (origin t r z) r x W
  refine (Horizon.eval_eq (layer A) (ProductAtlas.raise A) (Puncture.marked z)
    (U:=inspectAll d (origin t r z) r x U) (fun i => Lens.inspect_smooth (h i) b d) j).trans ?_
  have u := Lens.scale_heat h k b one_pos (Puncture.in_slab z) d j
  rwa [shift] at u

end Ricci5.Survey
