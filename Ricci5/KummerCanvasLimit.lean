import Ricci5.KummerCanvasJoint
import Ricci5.KummerCanvasForcing

/-! # Continuity of the source along moving spatial points without compactness of the full jet ball -/
set_option maxHeartbeats 1500000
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
    {p q : Room} {x y : C2} {M N : Form Room} 
    {V W : J → Field} {z : Y} {a : E} {j : J}
open Cylinder Upgrade WaveFront
open Spatial (unit)
variable {I : Type*} {d : Filter I} {D : I → J → Field}
    {R : J → Field} {f : Path} {F : I → Path}

theorem sample_limit (h : ∀ j, JetLimit d T (fun i => D i j) (R j) z)
    (g : ∀ j, Smooth T (R j) z)
    (k : ∀ᶠ i : I × Y in joint d T z, ∀ j, Smooth T (D i.1 j) i.2) :
    Tendsto (fun w : I × Y => sample (D w.1) w.2) (joint d T z) (𝓝 (sample R z)) := by
  rw [←transform_eq g]
  exact ((transform.continuous.tendsto _).comp (Canvas.jet h g k)).congr'
    (k.mono fun _ l => transform_eq l)

def fixed (t : ℝ) (w : I × E) : I × Y := (w.1,t,w.2)

theorem fixed_limit (d : Filter I) (m : t ∈ Icc 0 T) (x : E) :
    Tendsto (fixed (I:=I) t) (d ×ˢ 𝓝 x) (joint d T (t,x)) := by
  apply tendsto_fst.prodMk
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_const_nhds.prodMk_nhds tendsto_snd,Eventually.of_forall fun _ => m⟩

theorem output_limit (x : E) (m : t ∈ Icc 0 T)
    (h : ∀ j, JetLimit d T (fun i => D i j) (R j) (t,x))
    (g : ∀ j, Smooth T (R j) (t,x))
    (k : ∀ᶠ i : I × Y in joint d T (t,x), ∀ j, Smooth T (D i.1 j) i.2)
    (a : Ready s H (current f (t,x)) R (t,x))
    (l : Tendsto (fun w : I × E => current (F w.1) (t,w.2)) (d ×ˢ 𝓝 x)
      (𝓝 (current f (t,x)))) :
    Tendsto (fun w : I × E => output H (current (F w.1) (t,w.2)) (D w.1) (t,w.2))
      (d ×ˢ 𝓝 x) (𝓝 (output H (current f (t,x)) R (t,x))) := by
  have u := (sample_limit h g k).comp (fixed_limit d m x)
  have e := l.prodMk_nhds ((lateral_smooth.continuous.tendsto x).comp tendsto_snd)
  have k' : Tendsto (fun w : I × E => data (F w.1) (D w.1) (t,w.2))
      (d ×ˢ 𝓝 x) (𝓝 (data f R (t,x))) := e.prodMk_nhds u
  simp only [←realize]
  have y := (smooth_eval (p:=data f R (t,x)) (H:=H) a.sound a.pos).continuousAt.tendsto.comp
    k'
  exact y

end Ricci5.Canvas
