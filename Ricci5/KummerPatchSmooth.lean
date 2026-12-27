import Ricci5.KummerMetricCharts
import Ricci5.KummerConeShellCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Passing from smoothness in the atlas to smoothness of the four
real entries in every test of the physical norm. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open HodgeAffine Annular
set_option backward.isDefEq.respectTransparency false

def patchForm (P : BackgroundScale) (c : LocalPatch) (δ : ℝ) (w : OneForm) : E → E :=
  fun x j => c.values P δ w j x

theorem patch_smooth {P : BackgroundScale} {c : LocalPatch} {h : ℝ} {w : OneForm}
    (hu : SmoothInCharts w) (ok : Admissible P h c) (δ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (patchForm P c δ w) (closedBall 0 h) := by
  have H := hu.regular ok
  apply contDiffOn_pi.mpr
  intro j
  cases c with
  | core b i z =>
    obtain ⟨O,_,inc,sm⟩ := H
    let U := (fun q => CapHodgeScale.linear P.a (CenteredCap.point z q)) ⁻¹' O
    have point : ContDiff ℝ (⊤ : ℕ∞) (CenteredCap.point z) :=
      contDiff_const.add ((CenteredCap.adapted z).tangent.restrictScalars ℝ).contDiff
    have loc := (CapHodgeScale.linear P.a).contDiff.comp point
    have d : ContDiffOn ℝ (⊤ : ℕ∞)
        (CenteredCap.pullForm z (capNormal P.a δ w b i)) U :=
      ((CenteredCap.adapted z).dual.restrictScalars ℝ).contDiff.comp_contDiffOn
        ((contDiffOn_const (c:=multiplier P.a δ)).smul ((CapHodgeScale.linear P.a).contDiff.comp_contDiffOn
          (sm.comp loc.contDiffOn (fun _ hx => hx))))
    exact (ComplexChart.realForm_smoothOn d j).mono (fun _ hx => inc _ hx)
  | shell b i r z =>
    obtain ⟨O,_,inc,sm⟩ := H
    have loc : ContDiff ℝ (⊤ : ℕ∞) (fun x => r • location z x) :=
      (contDiff_const (c:=r)).smul (location_smooth.comp ((contDiff_const (c:=z)).prodMk contDiff_id))
    have d : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => r^(-δ) • inLift w b i (r • location z x))
        (closedBall (0:E) h) :=
      (contDiffOn_const (c:=r^(-δ))).smul (sm.comp loc.contDiffOn inc)
    refine ((cone_component_smooth j).comp_contDiffOn d).congr ?_
    intro x _
    change shellReal r δ b i z w j x = coneComponent _ j
    rw [shell_components,← shell_location,coneNormal_eval (P.ha.trans_le ok.1)]
  | window t =>
    obtain ⟨O,_,inc,sm⟩ := H
    exact (sm j).mono inc

end Physical
end Ricci5.Kummer.Concentration
