import Ricci5.KummerCanvasTransfer

/-! # Covariance of positivity and of the nonlinear source in atlas coordinates -/
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}
variable {τ : Transition a} {σ : ℝ} {ψ : C2 → C2}
namespace Bridge
variable (e : Bridge τ σ ψ) (g : τ.Transports V W) (l : Mount.Fits H K ψ u.value (lateral a))
    (m : Ready T H (Mount.turn σ u) V (t,a)) (n : Ready T K u W (t,τ.φ a))
include e g l

theorem positive (b : H.Regular u.value (lateral a)) (c : K.Regular u.value (lateral (τ.φ a)))
    (m : definite K u W (t,τ.φ a)) : definite H (Mount.turn σ u) V (t,a) := by
  rw [←e.lateral_eq] at c
  have p := (l.background e.sign e.jac b c).base
  intro y hy
  have d : recast τ.L y ≠ 0 := (map_ne_zero_iff _ (recast τ.L).injective).mpr hy
  have h := m _ d
  simp only [Residual.Jet.add_val,sample_val,add_apply] at h ⊢
  change (H.back (Mount.turn σ u) (lateral a)).val y y + decode (live V (t,a)) y y > 0
  rw [p,e.val g,e.lateral_eq]
  exact h

include m n
theorem output_eq :
    output H (Mount.turn σ u) V (t,a) =
      ProductAtlas.assign τ.L.toContinuousLinearMap (output K u W (t,τ.φ a)) := by
  have c : K.Regular u.value (ψ (lateral a)) := by rw [e.lateral_eq]; exact n.sound.regular
  have rn := Canvas.regular (z:=(t,τ.φ a)) (V:=W) n.smooth
  have r : ContDiffAt ℝ 2 (sectionAt W t (height (τ.φ a))) (0,ψ (lateral a)) := by
    rw [e.lateral_eq]
    exact rn
  have v : (K.input u (ψ (lateral a))).Valid
      (spatial (sectionAt W t (height (τ.φ a))) (0,ψ (lateral a))) := by
    rw [e.lateral_eq]
    exact n.valid
  apply test
  intro y z
  have h := l.source (U:=sectionAt V t (height a)) (V:=sectionAt W t (height (τ.φ a))) e.sign e.jac m.sound.regular c (Canvas.regular (z:=(t,a)) (V:=V) m.smooth) r
    (e.pulls g t) m.valid v frame y z
  rw [e.lateral_eq] at h
  rw [assign,m.value,n.value]
  exact h

end Bridge

end Ricci5.Canvas
