import Ricci5.KummerPanelTruncation

/-! # The physical projected source subspace and admissibility of every finite drive -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

structure Source (i : Stage s) (F : Tensor) : Prop where
  regular : Forcing i.T s.p.α F
  orthogonal : TestZone.Orthogonal patch i.T i.path F

theorem pulse_source (i : Stage s) (v : Modes n) : i.Source (i.pulse n v) :=
  ⟨Outside.admissible i.gate s.p.holder _ _ _ _,
    Outside.orthogonal AxialFamily.fits i.gate.pos i.valid.ready.band (wide i.small i.cut i.phase)
      _ _ _ _⟩

theorem pulse_zero (i : Stage s) (v : Modes n) (e : duration s / 2 < t) (p : FiveManifold) :
    i.pulse n v (t,p) = 0 :=
  Outside.stop (duration_pos s) (fun j => not_lt.mpr j.2 e) _ _ _ _

theorem Source.add (a : i.Source F) (b : i.Source D) : i.Source (F + D) :=
  ⟨source_add a.regular b.regular,orth_add i.valid a.regular b.regular a.orthogonal b.orthogonal⟩

theorem Source.scale (a : i.Source F) (r : ℝ) : i.Source (r • F) :=
  ⟨source_scale a.regular r,orth_scale a.orthogonal r⟩

theorem zero_source (i : Stage s) : i.Source 0 := by
  simpa using (i.pulse_source (0 : Modes 0))

theorem erased (i : Stage s) (h : Forcing i.T s.p.α F) : i.Source (TestZone.erase AxialFamily.fits i.path F) :=
  ⟨TestZone.admissible AxialFamily.fits i.valid.ready (i.valid.source h),
    TestZone.annihilate AxialFamily.fits i.valid.ready (i.valid.source h)⟩

structure Reply (i : Stage s) (F : Tensor) (v : Modes n) (U : Tensor) : Prop where
  source : i.Source F
  symmetric : ProductAtlas.Symmetric U
  heat : Equation i.valid.atlas.atlas (CapWrite.reaction AxialFamily.fits i.path i.T) (F+i.pulse n v) U
  sampled : i.test n U = 0

end Stage

end Ricci5.Panel
