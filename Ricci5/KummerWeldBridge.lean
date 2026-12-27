import Ricci5.KummerWeldState

/-! # The background, perturbed metric and generator transform together -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Pencil.Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Epoch (stop region line perturb law chart)
open Balance (co components traceConn)
open Channel (Law)
variable {B : Site} {v : Room} {C : Change Room} {D₀ D₁ : Law} {y₀ : Y}

variable {τ : Transition a} {σ : ℝ} {ψ : C2 → C2}
omit [FlatShape] in
theorem link (e₀ : Canvas.Bridge τ σ ψ) (g : τ.Transports V W)
    (d : Mount.Fits H K ψ u.value (lateral a))
    (m : Canvas.Ready T H (Mount.turn σ u) V (t,a))
    (n : Canvas.Ready T K u W (t,τ.φ a)) :
    (realize (H.input (Mount.turn σ u) (lateral a)) (sample V (t,a))).Carries
      (realize (K.input u (lateral (τ.φ a))) (sample W (t,τ.φ a)))
      (Residual.change (d.regular σ) (Canvas.recast τ.L) e₀.jac) := by
  have c : K.Regular u.value (ψ (lateral a)) := by rw [e₀.lateral_eq]; exact n.sound.regular
  have rn := Canvas.regular (z:=(t,τ.φ a)) (V:=W) n.smooth
  have r : ContDiffAt ℝ 2 (sectionAt W t (height (τ.φ a))) (0,ψ (lateral a)) := by
    rw [e₀.lateral_eq]
    exact rn
  have j := d.total (U:=sectionAt V t (height a)) (V:=sectionAt W t (height (τ.φ a)))
    e₀.sign e₀.jac m.sound.regular c (Canvas.regular (z:=(t,a)) (V:=V) m.smooth) r
    (e₀.pulls g t)
  have k := d.reference (u:=u) e₀.sign e₀.jac m.sound.regular c
  have w := d.advect (u:=u) e₀.sign e₀.jac
  rw [e₀.lateral_eq] at j k w
  exact ⟨j,k,w⟩

end Ricci5.Weld
