import Ricci5.KummerEchoLimits

/-! # Using a unit time window at an arbitrary observation -/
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
def origin (t r : ℝ) (z : Y) := t + r^2 * Puncture.bias z

theorem move (t r : ℝ) (x : E) (z y : Y) :
    (zoom (origin t r z) r x).act y =
      (zoom t r x).act (Puncture.slide (Puncture.bias z) y) := by
  refine Prod.ext ?_ rfl
  change t+r^2*Puncture.bias z+r^2*y.1 = t+r^2*(y.1+Puncture.bias z)
  ring

theorem shift (t r : ℝ) (x : E) (z : Y) :
    (zoom (origin t r z) r x).act (Puncture.mark z) = (zoom t r x).act z := by
  rw [move,Puncture.middle]

theorem translate (d t r : ℝ) (x : E) (F : Field) (z : Y) :
    Puncture.window z (inspect d t r x F) = inspect d (origin t r z) r x F := by
  funext y
  simp only [Puncture.window,Function.comp_apply,inspect,move]

theorem maps (h : ((zoom t r x).act z).1 ∈ Ioo 0 T) :
    ∀ᶠ y in 𝓝 (Puncture.mark z), ((zoom (origin t r z) r x).act y).1 ∈ Icc 0 T := by
  have a : Continuous (fun y => ((zoom (origin t r z) r x).act y).1) := by
    change Continuous (fun y : Y => origin t r z + r^2*y.1)
    fun_prop
  rw [←shift] at h
  exact a.continuousAt.eventually (Icc_mem_nhds h.1 h.2)

end Ricci5.Survey
