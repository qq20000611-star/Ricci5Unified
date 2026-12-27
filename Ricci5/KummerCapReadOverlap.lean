import Ricci5.KummerCapReadSite
import Ricci5.KummerCapReadVertical

/-! # The same transverse directions in any two sites above an affine point -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

theorem other (b : Tip) (h : p ∈ affineDomain) (k : p.1 ≠ 0) (r : ℝ) :
    affineChange p ∈ affineDomain ∧ realPoint b false p r = realPoint b true (affineChange p) r := by
  let f : affineDomain := ⟨p,h⟩
  let y := chartParam b false f
  have m : y ∈ chartSet b false := param_mem _ _ _
  have n : y ∈ chartSet b true := by
    refine ⟨m.1,m.2.1,?_⟩
    have e := (chart_reconstruct _ _ _ m).2.2.1
    rw [coordinates_param] at e
    rw [←e]
    change 0 < 1 - ((1-Complex.normSq p.1)/(1+Complex.normSq p.1))
    have u := Complex.normSq_pos.mpr k
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  let g := affineChart b true ⟨y,n⟩
  have a : chartParam b true g = y := congrArg Subtype.val ((affineChart b true).left_inv ⟨y,n⟩)
  have e : g.val = affineChange p := by
    change coordinates b true y = _
    rw [(cap_coordinates_change b false true y m n).1]
    unfold y
    rw [coordinates_param]
    rfl
  have u := e ▸ g.property
  refine ⟨u,Prod.ext ?_ rfl⟩
  rw [actual b false h,actual b true u,show (⟨affineChange p,u⟩:affineDomain) = g from Subtype.ext e.symm]
  exact a.symm

theorem jac (m : P ∈ (site b d a).chart.source) (n : P ∈ (site b d' a').chart.source)
    (i : C2) :
    (site b d a).jac (site b d' a') P (embed i) =
      embed (fderiv ℂ (capChange d d') ((site b d a).plane P.1) i) := by
  have t := (((site b d a).source _).mp m).1
  have v := (((site b d' a').source _).mp n).1
  have g := (site b d a).plane.map_source t
  have e : (site b d a).plane.symm ((site b d a).plane P.1) ∈
      (site b d' a').plane.source := by rwa [(site b d a).plane.left_inv t]
  have l := (@cap_chart_formula _ b b d d' (nonempty b d) (nonempty b d') _ g e).2.2
  have k : (site b d a).change (site b d' a') =ᶠ[𝓝 ((site b d a).plane P.1)] capChange d d' := l
  rw [BaseMetric.split_jac m n,k.fderiv_eq]
  simp only [embed_eq,lateral,height,flat.symm_apply_apply]

end Ricci5.CapRead
