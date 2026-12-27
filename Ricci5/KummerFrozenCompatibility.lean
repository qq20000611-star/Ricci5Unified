import Ricci5.KummerFrozenAtlas

/-! # Freezing the period commutes with chart changes -/
set_option maxHeartbeats 170000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Frozen

open Kummer Kummer.AxisHeat Kummer.Residual
open ProductAtlas AtlasHeat Parametrix
open HeatGauge (eu)
open ALE (Spin)
open Collar (Fits)
open BaseMetric (period reference lateral height)
variable [FlatShape] {T S α t : ℝ} {v : Spin} {x : E} {u : Space5} {z : Y}
  {a b : Site} {U W F : Tensor} {f : BaseMetric.Path}

open SliceHeat
variable {s : Fits S} {p : ℝ × FiveManifold} {R : Tensor → Tensor} {g : G}

namespace Strip
variable (d : Strip S T α f)
include d

omit d in
theorem physical (m : p ∈ (a.frame (op s f a)).map.source) :
    period f (p.1,a.chart p.2) = f p.1 p.2.2 := by
  have k := (a.frame (op s f a)).source.mp m
  have e := congrArg Prod.snd (a.chart.left_inv k)
  rw [a.back] at e
  exact congrArg (f p.1) e

omit d in
theorem apply_at (s : Fits S) (T : ℝ) (a : Site) (W : J → Field) (c : J)
    (h : period f z = v) :
    (op s f a).act T W c z = (operator (a.take (model s v))).act T W c z := by
  simp only [op,operator,Coeff.act,Coeff.principal,Coeff.contract,coefficients,geometry,dual,h]

omit d in
theorem frame_eval (q : Coeff J) (a : Site) (T : ℝ) (U : Tensor) (p : ℝ × FiveManifold) :
    (a.frame q).op T U p = (a.pick p.2).symm
      (fun c => q.act T (a.take U) c (p.1,a.chart p.2)) := rfl

theorem atPoint (m : p ∈ (d.frame a).map.source) (U : Tensor) :
    (d.frame a).op T U p = (localFrame (model d.fits (f p.1 p.2.2)) a).op T U p := by
  have e := physical (a:=a) (s:=d.fits) (f:=f) m
  unfold frame localFrame
  rw [frame_eval,frame_eval]
  have r := funext fun c => apply_at d.fits T a (a.take U) c e
  exact congrArg (a.pick p.2).symm r

omit d in
theorem compat_pair (h : Admissible T α W) (m : p ∈ zone T FiveManifold)
    (l : p.2 ∈ a.chart.source) (n : p.2 ∈ b.chart.source)
    (u : ∀ c, Smooth T (a.take U c) (p.1,a.chart p.2)) :
    (localFrame W a).op T U p = (localFrame W b).op T U p :=
  h.compatible _ (h.mem a) _ (h.mem b) p m
    ((localFrame W a).source.mpr l) ((localFrame W b).source.mpr n) U u

theorem compatible : d.atlas.Compatible := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ p m l n U j
  have k := admissible d.fits (d.ready.band p.1 p.2.2) d.fraction d.pos
  rw [d.atPoint (a:=a) l U,d.atPoint (a:=b) n U]
  apply compat_pair k m ((d.frame a).source.mp l) ((d.frame b).source.mp n)
  exact j

end Strip

end Ricci5.Frozen
