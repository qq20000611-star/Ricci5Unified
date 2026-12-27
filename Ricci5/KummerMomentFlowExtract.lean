import Ricci5.KummerMomentFlowDrift
import Ricci5.KummerWardLimits

/-! # Joint convergence of the cap fields under moving observations -/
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

def Follows (d : Filter I) (t : ℝ) (D : I → CapRead.Data) (R : CapRead.Data) :=
  ∀ A : Site, ∀ x ∈ A.chart.target,
    Tendsto (fun w : I × E => live (D w.1 A) (t,w.2)) (d ×ˢ 𝓝 x) (𝓝 (live (R A) (t,x)))

theorem profile (s : Collar.Fits S) (m : t ∈ Icc 0 T) (g : Model T S b R W)
    (u : Arc) (k : r ∈ u.map.target) (j : Bool) (y : C2) :
    W t r j y = keep S y • block (live (R (site b j u)) (t,flat (y,r))) := by
  by_cases h : y ∈ affineDomain
  · exact g.chart t m u r k j y h
  rw [(g.away _ h).self_of_nhds t m r j,(off s h).self_of_nhds,zero_smul]

theorem follows (s : Collar.Fits S) (m : t ∈ Icc 0 T) (g : Model T S b R W)
    (h : ∀ᶠ i in d, Model T S b (D i) (H i)) (f : Follows d t D R) (r : ℝ) :
    Varies d (fun i => H i t r) (W t r) := by
  intro j y
  obtain ⟨u,e⟩ := arc_at r
  by_cases k : y ∈ affineDomain
  · have a : Continuous (fun p : C2 => flat (p,r)) := by fun_prop
    have q := (f _ _ (CapRead.place b j k e)).comp
      ((tendsto_fst (g:=𝓝 y) (f:=d)).prodMk ((a.tendsto y).comp tendsto_snd))
    have l := ((keep_smooth S).continuous.tendsto y).comp (tendsto_snd (f:=d))
    rw [profile s m g u e]
    apply (l.smul (block.continuous.continuousAt.tendsto.comp q)).congr'
    filter_upwards [tendsto_fst.eventually h] with x v
    exact (profile s m v u e _ _).symm
  rw [(g.away _ k).self_of_nhds t m r j]
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_fst.eventually h,tendsto_snd.eventually (off s k)] with x a l
  rw [profile s m a u e,l,zero_smul]

end Ricci5.MomentFlow
