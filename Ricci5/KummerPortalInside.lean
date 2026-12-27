import Ricci5.KummerPortalAffine
import Ricci5.KummerPortalStage
import Ricci5.KummerCapLensBolt

/-! # Compatibility with both moving charts on the inner ALE domain -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Portal

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Pencil (Sheet Stroke)
open Canvas (Room sample decode)
open BaseMetric (height lateral)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

variable [FlatShape] {U N : Tensor} {A : Site}

open Kummer.Main (Setup)
open AxialFamily (fits patch)
open Panel (Stage)
variable {L : Setup} {i : Stage L}

theorem fits_cap (h : Mark.Band a) (k : 0 < r) (d : Bool) (b : Tip)
    (j : radiusSq (axes r p) < patch)
    (l : radiusSq (axes r p) < 64 * Mark.scale a) :
    Mount.Fits (pulled r d) (Canvas.plate patch (.cap b d)) (axes r) a p := by
  have e : ContinuousAt (fun z : Spin × C2 => radiusSq (axes r z.2)) (a,p) :=
    radiusSq_continuous.continuousAt.comp ((axes r).continuous.continuousAt.comp continuousAt_snd)
  have g : ContinuousAt (fun z : Spin × C2 => 64 * Mark.scale z.1) (a,p) :=
    continuousAt_const.mul (h.smooth.continuousAt.comp (f:=Prod.fst) (g:=Mark.scale) continuousAt_fst)
  have n : ∀ᶠ z : Spin × C2 in 𝓝 (a,p), Mark.Band z.1 ∧ radiusSq (axes r z.2) < patch ∧
      radiusSq (axes r z.2) < 64 * Mark.scale z.1 :=
    (continuousAt_fst.eventually h.nearby).and ((e.eventually (gt_mem_nhds j)).and (e.eventually_lt g l))
  refine ⟨(axes r).contDiff.contDiffAt,?_,?_⟩
  · filter_upwards [n] with z m y w
    simp only [pulled,Canvas.plate,Collar.vertical,ContinuousLinearMap.fderiv,pull_eval,
      (Collar.near_bolt m.1 fits.pos m.2.1.le m.2.2 d).1]
  filter_upwards [n] with z m w
  simp only [pulled,Canvas.plate,Collar.horizontalMap,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,(Collar.near_bolt m.1 fits.pos m.2.1.le m.2.2 d).2]
  simpa only [inv_inv] using inverse (inv_pos.mpr k) (Mark.innerMap' d z.1 (axes r z.2) w)

theorem Active.cap (h : Active i U N) (k : 0 < r) (b : Tip) (d : Bool)
    (m : t ∈ Icc 0 i.T) (j : radiusSq (axes r (lateral x)) < patch)
    (l : radiusSq (axes r (lateral x)) <
      64 * Mark.scale (Rhythm.line L i.l i.H t (height x)).value) :
    Law i.T (pulled r d) (Rhythm.line L i.l i.H t (height x))
      (CapLens.carry r b d U) (CapLens.carry r b d N) (t,x) := by
  have f := CapLens.tangent k x
  have y : lateral (CapLens.frame r x) ∈ affineDomain := by
    rw [f.1]
    exact CapRead.inside fits (le_trans j.le (by linarith [fits.pos]))
  obtain ⟨a,e⟩ := arc_at (height (CapLens.frame r x))
  have n := CapLens.at_site y e b d
  have g : CapLens.frame r x ∈ BaseMetric.domain patch (CapRead.site b d a) :=
    ⟨n,(CapRead.site b d a).chart.map_target n,mem_univ _⟩
  have u := h.reads _ (t,CapLens.frame r x) g m
  simp only [f.2] at u
  have q := h.band (t,x) m
  exact u.pull (sound q k d _) (bridge k x) (fits_cap q k d b j l)
    (CapLens.transports k y e U) (CapLens.transports k y e N)
    (CapLens.carry_smooth y h.regular L.p.holder i.cut.pos m)

end Ricci5.Portal
