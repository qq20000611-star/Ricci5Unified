import Ricci5.KummerCanvasBridge

/-! # Compatibility of the atlas reader with signed changes of frame -/
set_option maxHeartbeats 900000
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
variable (e : Bridge τ σ ψ) (g : τ.Transports V W)
include e g

theorem pulls (t : ℝ) :
    Pullback (Mount.map σ ψ) (sectionAt W t (height (τ.φ a)))
      (sectionAt V t (height a)) (0,lateral a) := by
  filter_upwards [(near a).eventually g,e.map,e.diff] with p l m n y z
  unfold sectionAt
  rw [l t,assign,n,n,m]

theorem val (t : ℝ) (y z : Room) :
    decode (live V (t,a)) y z =
      decode (live W (t,τ.φ a)) (recast τ.L y) (recast τ.L z) := by
  have h := (e.pulls g t).self_of_nhds y z
  unfold sectionAt at h
  rw [←e.jac,point_center,Mount.map_zero,e.lateral_eq,point_center] at h
  exact h

end Bridge

def definite (H : Sheet C2) (u : Stroke) (V : J → Field) (z : Y) : Prop :=
  Positive ((H.back u (lateral z.2)) + sample V z).val

structure Ready (T : ℝ) (H : Sheet C2) (u : Stroke) (V : J → Field) (z : Y) : Prop where
  sound : H.Sound u.value (lateral z.2)
  smooth : ∀ c, Smooth T (V c) z
  pos : definite H u V z

theorem Ready.valid (m : Ready T H u V z) : (H.input u (lateral z.2)).Valid (sample V z) :=
  m.sound.valid (sym m.smooth) m.pos

def output (H : Sheet C2) (u : Stroke) (V : J → Field) (z : Y) :=
  encode ((H.input u (lateral z.2)).source frame (sample V z))

theorem Ready.value (m : Ready T H u V z) :
    decode (output H u V z) = (H.input u (lateral z.2)).source frame (sample V z) :=
  decode_encode (Input.sym m.valid frame)

end Ricci5.Canvas
