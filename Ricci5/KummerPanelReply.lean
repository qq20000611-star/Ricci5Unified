import Ricci5.KummerPanelSource

/-! # Exact constraints, compact regularity and the unforced late equation -/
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

namespace Reply
variable (h : i.Reply F v U)
include h

theorem zero : ∀ x, U (0,x) = 0 := h.heat.zero
theorem regular : RegularField i.T s.p.α U := i.valid.strong_iff.mp h.heat.strong
theorem record : CapRead.Regular i.T patch s.p.α i.path U := i.valid.record h.regular

theorem equation : i.valid.equation (F + i.pulse n v) U :=
  (i.valid.equation_iff.mp h.heat).2.2

theorem orthogonal : TestZone.Orthogonal patch i.T i.path U :=
  i.valid.preserved i.aperture h.regular h.zero
    (h.source.add (i.pulse_source v)).orthogonal h.equation

theorem localEquation (a : Site) {p : FiveManifold} (m : t ∈ Icc 0 i.T) (k : p ∈ a.chart.source) :
    ProductAtlas.action (Frozen.model AxialFamily.fits (i.path t p.2)) U a i.T t (a.chart p) =
      a.pick p ((F+i.pulse n v+CapWrite.reaction AxialFamily.fits i.path i.T U) (t,p)) :=
  h.equation a _ _ m k

theorem late (a : Site) {p : FiveManifold} (e : duration s/2 < t)
    (m : t ∈ Icc 0 i.T) (k : p ∈ a.chart.source) :
    ProductAtlas.action (Frozen.model AxialFamily.fits (i.path t p.2)) U a i.T t (a.chart p) =
      a.pick p ((F+CapWrite.reaction AxialFamily.fits i.path i.T U) (t,p)) := by
  rw [h.localEquation a m k,Pi.add_apply,Pi.add_apply,i.pulse_zero v e,add_zero,Pi.add_apply]

theorem tests (j : J) (d : ℝ) (l : Outer.Key n (parity j)) :
    zoom U j s.z (duration s) i.last d (-2,(Outer.testPoints n (parity j) l).val) = 0 :=
  Outside.sampled h.sampled j d l

end Reply

end Stage

end Ricci5.Panel
