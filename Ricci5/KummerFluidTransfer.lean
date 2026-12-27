import Ricci5.KummerFluidSource
import Ricci5.KummerSpatialJacobian

/-! # Ricci energy of a welded solution read through a twice differentiable isometry -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback Change)
open BaseMetric (placed tangent height lateral)
open HeatGauge (eu)
open Canvas (Room frame decode sample point sectionAt plate)
open AxialFamily (patch fits)
open Nonlinear (Solution)
open Epoch (stop region line perturb law)
open Osculate (Curve)
variable [FlatShape] {L : Kummer.Main.Setup} {l : ℝ} {A : Site}
  {z : Y} {t : ℝ} {X : FiveManifold} {p : Room}

variable (s₀ : Solution L l)

theorem transfer (m : z ∈ region L A)
    {F : Room → Room} {g : Room → Form Room} {B : Sharp Room}
    (u : ContDiffAt ℝ 2 F (0,lateral z.2))
    (v : ContDiffAt ℝ 2 g (F (0,lateral z.2)))
    (s : ∀ᶠ t in 𝓝 (0,lateral z.2), ∀ y r, g (F t) y r = g (F t) r y)
    (d : (spatial g (F (0,lateral z.2))).Metric B)
    (e : Pullback F g (source s₀ A z) (0,lateral z.2)) :
    energy (Weld.state s₀ A z) = norm frame (spatial g (F (0,lateral z.2))) B := by
  let o : Room := (0,lateral z.2)
  let H := plate patch A.index
  have a := Epoch.ready s₀ m
  have b := (Weld.reads s₀ m).actual
  have r : Pencil.Positive (source s₀ A z o) := by
    rw [source_eq,show point (height z.2) o = z.2 from Canvas.point_center z.2]
    exact b.positive
  have i : Function.Injective (fderiv ℝ F o) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    by_contra k
    have rr := r x k
    rw [e.self_of_nhds x x,h,map_zero] at rr
    simp at rr
  have k : H.Regular (path s₀ z 0).value (lateral z.2) := by
    rw [path_zero]
    exact a.sound.regular
  have n : Pencil.Positive ((H.shear (path s₀ z 0) (lateral z.2)).coord
      (H.back (path s₀ z 0) (lateral z.2) + sample (perturb s₀ A) z)).val := by
    rw [path_zero]
    exact b.positive
  obtain ⟨c,-,w⟩ := (curve s₀ m).transfer frame (Spatial.equiv _ i) rfl k u v s
    (Canvas.regular a.smooth) n e
  rw [path_zero] at w
  exact pulls w d b frame frame

end Ricci5.Fluid
