import Ricci5.KummerFrozenCoefficient

/-! # A uniformly parabolic atlas for the axially frozen operator on each closed time strip -/
set_option maxHeartbeats 160000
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

structure Strip (S T α : ℝ) (f : BaseMetric.Path) : Prop where
  fits : Fits S
  fraction : Fraction α
  pos : 0 < T
  ready : CapWrite.Ready S T α f

namespace Strip
variable (d : Strip S T α f)

theorem actual (d : Strip S T α f) : Admissible T α (reference d.fits f) :=
  BaseMetric.parabolic d.fits d.ready.toAdmissiblePeriod d.fraction d.pos

def frame (d : Strip S T α f) (a : Site) := a.frame (op d.fits f a)
def atlas (d : Strip S T α f) : Parabolic FiveManifold J T α where
  frames := Set.range d.frame
  regular := by
    rintro _ ⟨a,rfl⟩ z m l
    exact regular d.fits d.ready.toThin d.fraction d.pos ((d.frame a).target.mp m) l
  smooth := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ u m n
    exact ⟨Site.smooth (a:=a) (b:=b) m n,Site.smooth_matrix (a:=a) (b:=b) m n _ _⟩
  covers := by
    intro p
    obtain ⟨a,m⟩ := Site.cover p
    exact ⟨_,⟨a,rfl⟩,m⟩
  positive := by
    rintro _ ⟨a,rfl⟩ z m l
    have g := admissible d.fits (d.ready.at_point z) d.fraction d.pos
    obtain ⟨e,q,_⟩ := g.point a z ((d.frame a).target.mp m) l
    exact elliptic (G:=geometry d.fits f a) (B:=dual d.fits f a) (z:=z)
      (layer_metric (U:=a.take (model d.fits (period f z))) (z:=z) (T:=T) e q)

theorem mem (a : Site) : d.frame a ∈ d.atlas.frames := ⟨a,rfl⟩

end Strip

end Ricci5.Frozen
