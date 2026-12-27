import Ricci5.KummerFrozenSection

/-! # The cap term acts on precisely the same first order data in the frozen atlas -/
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

namespace Strip
variable (d : Strip S T α f)
include d

omit d in
theorem in_frame {ι : Type} {L : Prefixes ι T} {V : ι → Tensor} (a : Site)
    (q r : Coeff J) (M : BasisChange)
    (h : ∀ p ∈ zone T FiveManifold, p ∈ ((a.frame q).adjust M).map.source →
      InFrame L α ((a.frame q).adjust M) V p) :
    ∀ p ∈ zone T FiveManifold, p ∈ ((a.frame r).adjust M).map.source →
      InFrame L α ((a.frame r).adjust M) V p := h

omit d in
theorem out_frame {ι : Type} {L : Prefixes ι T} {V : ι → Tensor} (a : Site)
    (q r : Coeff J) (M : BasisChange)
    (h : ∀ z ∈ ((a.frame q).adjust M).map.target, z ∈ slab T →
      ∀ c, Uniform L α (fun i => ((a.frame q).adjust M).view (V i) c) z) :
    ∀ z ∈ ((a.frame r).adjust M).map.target, z ∈ slab T →
      ∀ c, Uniform L α (fun i => ((a.frame r).adjust M).view (V i) c) z := h

theorem original {ι : Type} {L : Prefixes ι T} {V : ι → Tensor}
    (h : Family L d.atlas.atlas V) : Family L d.actual.atlas.atlas V := by
  rintro _ ⟨_,⟨a,rfl⟩,M,rfl⟩ 
  exact in_frame a (op d.fits f a) (operator (a.take (reference d.fits f))) M
    (h _ (d.atlas.adjusted M (d.mem a)))

theorem transfer {ι : Type} {L : Prefixes ι T} {V : ι → Tensor}
    (h : Output L d.actual.atlas.atlas V) : Output L d.atlas.atlas V := by
  rintro _ ⟨_,⟨a,rfl⟩,M,rfl⟩ 
  exact out_frame a (operator (a.take (reference d.fits f))) (op d.fits f a) M
    (h _ (d.actual.atlas.adjusted M (d.actual.mem a)))

theorem feedback : LinearFeedback d.atlas.atlas (CapWrite.reaction d.fits f T) := by
  have g := CapWrite.feedback d.fits d.ready d.fraction d.pos d.actual
  have e {W : Tensor} (w : Strong d.atlas.atlas W) : Strong d.actual.atlas.atlas W :=
    (ProductAtlas.strong_iff d.actual d.fraction).mpr (d.strong_iff.mp w)
  refine ⟨⟨?_,fun u v => g.sub (e u) (e v)⟩,fun v h => g.scale v (e h)⟩
  intro ι L V h
  exact d.transfer (g.bounded (d.original h))

end Strip

end Ricci5.Frozen
