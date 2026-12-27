import Ricci5.KummerTransverseTensor

/-! # Uniform control of every entry in the adapted frame, through the entire bolt -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

open ALE (rad amp Spin)
variable {H : ι → Y → Bool → C2 → Form C2} {B : Field}
  {A : Bool → C2 → Form C2} {Q : Space4 → Mat4}

variable {J : Kernel}
open EguchiHanson.AngularForms

theorem smooth_weight (J : Kernel) (g : Mild T α B z) (k : 0 < B z)
    (i j : Fin 4) (u : Space4) :
    Coefficient T α (fun x : Space4 => fun y => J.eval i j (x 0,B y)) u z := by
  apply smooth g (φ:=fun x : Space4 × ℝ => J.eval i j (x.1 0,x.2))
  exact (J.smooth i j (u 0,B z) k).comp (u,B z)
    (show ContDiffAt ℝ 1 (fun x : Space4 × ℝ => (x.1 0,x.2)) (u,B z) from by fun_prop)

variable [FlatShape]

theorem moving (k : 0 < b) (h : den d u ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ 1 (fun x : Space4 × ℝ =>
      vector d (rad x.2 (x.1 0)) x.1 (Spatial.unit i)) (u,b) := by
  have r := (smooth_rad (v:=(u 0,b)) k).comp (u,b)
    (show ContDiffAt ℝ 1 (fun x : Space4 × ℝ => (x.1 0,x.2)) (u,b) from by fun_prop)
  have m := (smooth_vector h (ALE.rad_pos k (u 0)) (Spatial.unit i)).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)
  exact ContDiffAt.comp (u,b) m (r.prodMk contDiffAt_fst)

def sample (J : Kernel) (B : Field) (H : ι → Y → Bool → C2 → Form C2) (d : Bool)
    (x : Space4) (a : ι) (y : Y) :=
  ∑ i, ∑ j, J.eval i j (x 0,B y) *
    inspect (tensor (H a y)) d (rad (B y) (x 0)) x i j

theorem prepared (J : Kernel) (h : Controlled L α H z) (g : Mild T α B z) (p : 0 < B z)
    (d : Bool) (u : Space4) (m : den d u ≠ 0) :
    Germ L α (sample J B H d) u z := by
  apply Germ.sum
  intro i
  apply Germ.sum
  intro j
  exact (h.eval g (smooth_point m).continuousAt d (moving p m i) (moving p m j)).mul
    (smooth_weight J g p i j u)

end Ricci5.Transverse
