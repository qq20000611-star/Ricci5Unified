import Ricci5.KummerEpochPatch
import Ricci5.KummerRenderAxis

/-! # Period fields with their full pointwise jets -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

variable (s₀ : Solution L l)

def phase (i : Fin 3) (z : Y) := (line s₀ z).value i

theorem axes : Render.Axes (phase s₀) := by
  intro i j h t z
  have e : height (Upgrade.slide j t z).2 = height z.2 := by
    change (z.2 + t • Kummer.AxisHeat.e j) 0 = z.2 0
    simp [Kummer.AxisHeat.e,Ne.symm h]
  unfold phase line
  rw [e]
  rfl

theorem phase_data (m : z ∈ region L A) (i : Fin 3) :
    Second (stop L) L.p.α (phase s₀ i) z ∧
    ds 0 (phase s₀ i) z = (line s₀ z).slope i ∧
    ds 0 (ds 0 (phase s₀ i)) z = (line s₀ z).bend i ∧
    AtlasHeat.rate (stop L) (phase s₀ i) z = (line s₀ z).speed i := by
  obtain ⟨a,_,_,h⟩ := select s₀ m
  let U := L.field l s₀.X i
  let F := AxialFamily.read L.slab a.T (U .v)
  have e : read (stop L) F =ᶠ[𝓝 z] phase s₀ i := by
    have c : ContinuousAt (fun y : Y => y.1+stop L) z := by fun_prop
    filter_upwards [c.tendsto.eventually (isOpen_Ioo.eventually_mem h.old)] with y k
    change U .v (AxialFamily.stamp L.slab a.T (y.1+stop L),y.2 0) = _
    rw [AxialFamily.stamp_on _ ⟨k.1.le,k.2.le⟩]
    rfl
  obtain ⟨_,q,b⟩ := AxialFamily.global s₀.mem i
  have u := (Setup.field_regular s₀.mem i).1
  have r := AxialFamily.regular a.cut u b q (move (stop L) z)
  have k : move (stop L) z ∈ slab a.T := ⟨h.old.1.le,h.old.2.le⟩
  have d := AxialFamily.axial a.cut u (move (stop L) z)
  have o := AxialFamily.time_rate a.cut u k
  have w (s : Kummer.Terminal.Slot) : AxialFamily.read L.slab a.T (U s) (move (stop L) z) =
      U s (L.b+(z.1+stop L),z.2 0) := by
    change U s (AxialFamily.stamp L.slab a.T (move (stop L) z).1,z.2 0) = _
    rw [AxialFamily.stamp_on L.slab k]
    rfl
  refine ⟨(h.second r).congr e,?_,?_,?_⟩
  · rw [← (same_ds e 0).eq_of_nhds]
    exact d.1.trans (w .z)
  · rw [← (same_ds (same_ds e 0) 0).eq_of_nhds]
    exact d.2.trans (w .zz)
  · rw [← (same_rate e).eq_of_nhds,h.rate_eq (r.smooth.self_of_nhdsWithin k)]
    exact o.trans (w .t)

end Ricci5.Epoch
