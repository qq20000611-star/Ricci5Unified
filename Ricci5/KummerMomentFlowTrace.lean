import Ricci5.KummerMomentFlowExtract

/-! # Passage of first axial derivatives and field values to the compact moment tests -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MomentFlow

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open CapRead Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
variable [FlatShape] {L : Setup} {c M l T t r S : ℝ} {a : Panel.Stage L} {z : Y}
    {P : FiveManifold} {x : E} {j : J} {U F : Tensor} {b : Tip}
    {I : Type*} {p : Ultrafilter I} {d : Filter I} {v : I → Tensor}
    {D : I → CapRead.Data} {R : CapRead.Data}
    {H : I → CapRead.View} {W : CapRead.View}

omit [FlatShape] in
theorem embed (m : t ∈ Icc 0 T) (d : Filter I) (x : E) :
    Tendsto (fun w : I × E => (w.1,t,w.2)) (d ×ˢ 𝓝 x) (joint d T (t,x)) := by
  refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => m⟩)
  exact tendsto_const_nhds.prodMk_nhds tendsto_snd

theorem body (f : Follows p t (fun i => views (v i)) (views U))
    (h : Transverse.Eligible (field S b U t r))
    (e : ∀ᶠ i in p, Transverse.Eligible (field S b (v i) t r))
    (s : Collar.Fits S) (m : t ∈ Icc 0 T) :
    Family p (fun i => field S b (v i) t r) (field S b U t r) :=
  ⟨follows s m (model s T _ _) (H:=fun i => field S b (v i))
    (Eventually.of_forall fun _ => model s T _ _) f r,h,e⟩

structure Traces (p : Ultrafilter I) (T : ℝ) (v : I → Tensor) (U : Tensor) : Prop where
  good : CapRead.Good T U
  near : ∀ᶠ i in p, CapRead.Good T (v i)
  fields : ∀ A : Site, ∀ z : Y, z.2 ∈ A.chart.target → z ∈ slab T →
    ∀ j, JetLimit p T (fun i => A.take (v i) j) (A.take U j) z

theorem tracks (g : Ward.Available p a c M v) (h : Tendsto v p (𝓝 U)) :
    Traces p a.T v U :=
  ⟨CapRead.good (g.regular h) L.p.holder,
    g.mono fun _ e => CapRead.good (Ward.regular e) L.p.holder,
    fun _ _ m l => g.limit h l m⟩

namespace Traces
variable (g : Traces p T v U) (m : t ∈ Icc 0 T) (s : Collar.Fits S)
include g m

theorem first : Follows p t (fun i => views (v i)) (views U) :=
  by
    intro A x e
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (g.fields A (t,x) e m j).value
    unfold Upgrade.Converges at h
    have k := h.comp (embed m p.toFilter x)
    exact k

theorem gradient : Follows p t (fun i => axial (views (v i))) (axial (views U)) :=
  by
    intro A x e
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (g.fields A (t,x) e m j).spatial 0
    unfold Upgrade.Converges at h
    have k := h.comp (embed m p.toFilter x)
    exact k

include s

theorem value (b : Tip) (r : ℝ) :
    Family p (fun i => field S b (v i) t r) (field S b U t r) :=
  body (g.first m) (g.good.body s m b r) (g.near.mono fun _ a => a.body s m b r) s m

theorem derivative (b : Tip) (r : ℝ) :
    Family p (fun i => slope (field S b (v i)) t r) (slope (field S b U) t r) :=
  ⟨follows s m ((model s T b U).slope_model g.good.1)
    (H:=fun i => slope (field S b (v i)))
    (g.near.mono fun _ a => (model s T b _).slope_model a.1) (g.gradient m) r,
    g.good.axial s m b r,g.near.mono fun _ a => a.axial s m b r⟩

end Traces

end Ricci5.MomentFlow
