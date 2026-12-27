import Ricci5.KummerFluxObserved

/-! # A chart over the exceptional section in magnified coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space Sharp Change)
open ALE (Spin)
open Pencil (Sheet Stroke Input)
open Canvas (Room sample frame)
open BaseMetric (height lateral Good)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

variable [FlatShape] {U N : Tensor} {A : Site}
open Kummer.Main (Setup)
open AxialFamily (fits patch)
open Panel (Stage)
variable {L : Setup} {i : Stage L} {P : FiveManifold}

open Outside (component Reads Stem Above ρ)
open CapRead (site)
open Portal (Active See move)
variable {y u₀ : E} {B : Site} {o : Arc} {J₀ : ℝ}

def lifted (r : ℝ) (b : Tip) (d : Bool) (x : E) : FiveManifold :=
  CapRead.realPoint b d (lateral (CapLens.frame r x)) (height (CapLens.frame r x))

theorem on_bolt (c : Captured i U t (lifted r b d x) J₀) (h : Active i U N)
    (k : 0 < r) (m : t ∈ Icc 0 i.T)
    (j : radiusSq (Portal.axes r (lateral x)) < patch)
    (l : radiusSq (Portal.axes r (lateral x)) <
      64 * Mark.scale (Rhythm.line L i.l i.H t (height x)).value) :
    J₀ = sampled (Portal.pulled r d) (Rhythm.line L i.l i.H t (height x))
      (CapLens.carry r b d U) (t,x) := by
  have f := CapLens.tangent k x
  have y : lateral (CapLens.frame r x) ∈ affineDomain := by
    rw [f.1]
    exact CapRead.inside fits (le_trans j.le (by linarith [fits.pos]))
  obtain ⟨a,e⟩ := arc_at (height (CapLens.frame r x))
  have n := CapLens.at_site y e b d
  have g : CapLens.frame r x ∈ BaseMetric.domain patch (site b d a) :=
    ⟨n,(site b d a).chart.map_target n,mem_univ _⟩
  have u := h.reads _ (t,CapLens.frame r x) g m
  simp only [f.2] at u
  have q := h.band (t,x) m
  have w := pull (Portal.bridge k x) (CapLens.transports k y e U) (Portal.fits_cap q k d b j l)
    (h.cap k b d m j l).toReady u.toReady
  rw [lifted,← CapRead.realPoint_eq b d a,BaseMetric.split] at c
  rw [c (site b d a) ⟨(site b d a).chart.map_target n,mem_univ _⟩,
    (site b d a).chart.right_inv n,f.2]
  exact w.symm

theorem lifted_center (k : 0 < r) (b : Tip) (d : Bool) (p : C2) (s : ℝ) :
    lifted r b d (CapLens.center r p s) = CapRead.realPoint b d (CapScale.dilate r p) s := by
  rw [lifted,CapLens.center,CapLens.frame_at k,lateral,height,flat.symm_apply_apply]

end Ricci5.Flux

