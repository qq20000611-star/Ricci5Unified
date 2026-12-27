import Ricci5.KummerCanvasLimit
import Ricci5.KummerCanvasConvergence

/-! # Continuity of the global source at moving observations on every site -/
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
    {p q : Room} {x y : C2} {M N : Form Room} 
    {V W : J → Field} {z : Y} {a : E} {j : J}
open Cylinder Upgrade WaveFront
open Spatial (unit)
variable {I : Type*} {d : Filter I} {D : I → J → Field}
    {R : J → Field} {f : Path} {F : I → Path}
variable [FlatShape] {A B : Site} {P Q : FiveManifold} {U : Tensor}
    {i : ChartIndex} {S : ℝ} {v : I → Tensor}

theorem Valid.follows (h : Collar.Fits S)
    (m : t ∈ Ico 0 T) (n : t ∈ Icc 0 r)
    (e : Valid S T f U) (g : ∀ i, Valid S T (F i) (v i))
    (b : RegularField r α U) (k : ∀ i, RegularField r α (v i))
    (l : ∀ x : E, Tendsto (fun w : I × E => current (F w.1) (t,w.2)) (d ×ˢ 𝓝 x)
      (𝓝 (current f (t,x))))
    (q : ∀ A : Site, ∀ x ∈ A.chart.target, ∀ j,
      JetLimit d r (fun i => A.take (v i) j) (A.take U j) (t,x)) :
    MomentFlow.Follows d t (fun i => CapRead.views (supply h T (F i) (v i)))
      (CapRead.views (supply h T f U)) := by
  apply Canvas.extend h
  intro A x a
  obtain ⟨D,p⟩ := e.ready_here (z:=(t,x)) a m
  have s : ∀ j, Smooth r (A.take U j) (t,x) := fun j =>
    (b A (t,x) a.1 n j).smooth.self_of_nhdsWithin n
  have u : ∀ᶠ i : I × Y in joint d r (t,x), ∀ j, Smooth r (A.take (v i.1) j) i.2 := by
    have w : ∀ᶠ y in 𝓝[slab r] (t,x), y.2 ∈ A.chart.target :=
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually (A.chart.open_target.mem_nhds a.1))
    filter_upwards [tendsto_snd.eventually w,tendsto_snd.eventually self_mem_nhdsWithin]
      with i j o c
    exact (k i.1 A i.2 j o c).smooth.self_of_nhdsWithin o
  rw [e.live_at h (z:=(t,x)) a m]
  apply (output_limit (D:=fun i => A.take (v i)) x n (q A x a.1) s u p (l x)).congr'
  filter_upwards [tendsto_snd.eventually ((BaseMetric.domain_open S A).mem_nhds a)] with y j
  exact ((g y.1).live_at h (z:=(t,y.2)) j m).symm

end Ricci5.Canvas
