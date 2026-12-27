import Ricci5.KummerFoliationTime

/-! # The full tangential residual, evaluated before moment projection -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

def reference (f : Frame Space4 I) (B : ℝ → ℝ) (V : ℝ → Spin)
    (m : ℝ) (U : Spin) (Z : Space4) (p : Space Space4) :=
  (drift (motion B V) p).reference f 1 (inverse B p) (bundleJet (base B) p)
    0 (fibreTime (B p.1) m p.2) Z (ALE.beta (B p.1) U p.2) (timeD (B p.1) U p.2) 0 0

def force (f : Frame Space4 I) (B : ℝ → ℝ) (V : ℝ → Spin) (z m : ℝ)
    (U : Spin) (Z : Space4 → Space4) (x : Space4) : Mat4 :=
  Matrix.of fun i j => reference f B V m U (Z x) (z,x) (up (unit i)) (up (unit j))

theorem Good.force_eq (h : Good B V p) (f : Frame Space4 I) (m : ℝ)
    (U : Spin) (Z : Space4 → Space4) :
    force f B V p.1 m U Z p.2 =
      ALE.TT (B p.1) (ALE.velocity (B p.1) m U) p.2 - ALE.axial B V p.1 p.2 := by
  funext i j
  change reference f B V m U (Z p.2) p (up (unit i)) (up (unit j)) = _
  rw [reference,(h.splitting f).HH,Shift.axialPairand,h.time m U i j,Matrix.sub_apply,
    ←h.axial i j,zero_mul]
  ring

theorem Good.mixed (h : Good B V p) (f : Frame Space4 I) (m : ℝ)
    (U : Spin) (Z y : Space4) :
    reference f B V m U Z p axis (up y) = base B p Z y := by
  rw [reference,(h.splitting f).mixed,restrict h.metric]
  simp [spatial,Jet.val,leaf]

theorem Good.normal (h : Good B V p) (f : Frame Space4 I) (m : ℝ)
    (U : Spin) (Z : Space4) :
    let g := (drift (motion B V) p).split (bundleJet (base B) p)
    reference f B V m U Z p axis axis = - f.trace (inverse B p) (g.square (inverse B p)) / 2 := by
  dsimp only
  rw [reference,(h.splitting f).normal_block]
  ring

end Ricci5.Foliation
