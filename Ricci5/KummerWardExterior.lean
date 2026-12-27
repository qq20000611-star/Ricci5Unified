import Ricci5.KummerWardTransition

/-! # Exterior derivative bounds from uniform weighted observations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ward

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}
open Lens (zoom inspect)
open Pond (read states)
variable {I : Type*} {p : Ultrafilter I} {d : Filter I} {v : I → Tensor}
    {f : I → Field} {α : ℝ} {A B : Site} {y : E}

def Available (d : Filter I) (a : Stage L) (c M : ℝ) (v : I → Tensor) :=
  ∀ᶠ i in d, Expanded c a (v i) M

namespace Available
variable (h : Available d a c M v)
include h

theorem central (q : RingAt a) (j : J) (m : z ∈ Zone) :
    JetBound d 1 L.p.α (fun i => read c q j (v i)) z :=
  (Convey.window.controls (f:=fun i => read c q j (v i)) (M:=M) (α:=L.p.α)
    m (h.mono fun _ b => b q j)).bound L.p.holder

theorem exterior (q : Probe a) (j : J) :
    JetBound d a.T L.p.α (fun i => Outside.component (v i) j) (q.t,q.x) :=
  inspect_jet q.valid.admits a.cut.pos L.p.holder (inv_pos.mpr (q.valid.positive c))
    (h.central (.inl q) j ⟨Weighted.sub _ q.valid.admits.mark,by simp⟩)

theorem flat (q : Probe a) {u : E} (b : Outside.Reads A u q.x) :
    LocalJets d a.T L.p.α v A q.t (project q.x) := by
  intro j
  rw [b.chart]
  let φ := fun y : E => q.x + (y-u)
  have g : ContDiffAt ℝ ∞ φ u := by unfold φ; fun_prop
  have e : φ u = q.x := by simp [φ]
  have l : JetBound d a.T L.p.α (fun i => Outside.component (v i) j) (q.t,φ u) :=
    e.symm ▸ h.exterior q j
  apply (spatial (z:=(q.t,u)) a.cut.pos L.p.holder g l).congr
  have r : Tendsto (fun p : I × Y => p.2.2-u) (joint d a.T (q.t,u)) (𝓝 0) := by
    have f : Tendsto (fun p : I × Y => p.2.2) (joint d a.T (q.t,u)) (𝓝 u) :=
      continuousAt_snd.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
    simpa using f.sub_const u
  filter_upwards [r.eventually b.around] with p m
  have w := m.view (v p.1) j p.2.1
  rw [add_sub_cancel] at w
  exact (Outside.component_eq (z:=(p.2.1,φ p.2.2)) m.pos _ _).trans w

end Available

end Ricci5.Ward
