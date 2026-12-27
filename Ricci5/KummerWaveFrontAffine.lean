import Ricci5.KummerWaveFrontPass

/-! # Affineness in the tested tensor on the full interval -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.WaveFront

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

open SliceHeat

theorem linear_combo (m : t ∈ Ioo 0 a.T) (k : P ∈ A.chart.source)
    (u : RegularField a.T L.p.α U) (v : RegularField a.T L.p.α V) (r s : ℝ) :
    left L a.l a.H (r • U + s • V) A t P =
      r • left L a.l a.H U A t P + s • left L a.l a.H V A t P := by
  have b : (t,P) ∈ zone a.T FiveManifold := ⟨Ioo_subset_Icc_self m,trivial⟩
  have e : (t,P) ∈ (a.valid.frame A).map.source := (a.valid.frame A).source.mpr k
  have w {W : Tensor} (h : RegularField a.T L.p.α W) : At a.T (a.valid.frame A) W (t,P) :=
    a.valid.atlas.classical (a.valid.classical_iff.mpr h) (a.valid.mem A) b e
  have c := a.valid.strong_iff.mpr u
  have d := a.valid.strong_iff.mpr v
  have f := strong_scale a.cut.pos c r
  have g := strong_scale a.cut.pos d s
  have j := a.valid.feedback
  have h := a.valid.strong_iff.mp (strong_add a.cut.pos f g)
  rw [left_eq m k h,left_eq m k u,left_eq m k v,
    Frame.op_add a.cut.pos b (w (a.valid.strong_iff.mp f)) (w (a.valid.strong_iff.mp g)),
    op_scale a.cut.pos b _ (w u),op_scale a.cut.pos b _ (w v),
    j.add a.cut.pos f g b,Pi.add_apply,j.scale U c r b,j.scale V d s b,
    Pi.smul_apply,Pi.smul_apply,smul_sub,smul_sub]
  abel

theorem affine (q : Prepared L l) (h : X ∈ L.ball l)
    (m : t ∈ Ioo (duration L/2) (duration L)) (k : P ∈ A.chart.source)
    (u : U ∈ states L c l M) (v : V ∈ states L c l M) (r s : ℝ) :
    left L l X (r • U + s • V) A t P =
      r • left L l X U A t P + s • left L l X V A t P := by
  obtain ⟨a,b,d,w⟩ := MomentFlow.selected q h m.2
  have y : t ∈ Ioo 0 a.T := ⟨(late m).1,w⟩
  rw [←b,←d]
  exact linear_combo y k (Ward.state u b) (Ward.state v b) r s

end Ricci5.WaveFront
