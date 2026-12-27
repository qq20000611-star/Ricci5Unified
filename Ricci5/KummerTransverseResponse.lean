import Ricci5.KummerTransverseRotate
import Ricci5.KummerRecenterCommutator

/-! # The entire time and axial commutator acts by bounded multipliers -/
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

open Kummer.PeriodFrame
open scoped Quaternion
variable {ξ v : Spin} {A₀ : Y → Spin} {u₀ v₀ : ι → Field} {P : ι → Y → Spin}
  {H' : ι → Y → Bool → C2 → Form C2}

variable {Bt Bz Bzz : Field}

theorem divide (h : Mild T α B z) (p : 0 < B z) (k : Local T α Bt z) :
    Local T α (fun y => Bt y / B y) z := by
  simp only [div_eq_mul_inv]
  exact k.mul (h.comp (f:=Inv.inv) (contDiffAt_id.inv p.ne')).scalar

variable [FlatShape]

theorem response (h : Tested L α B H z) (e : Tested L α B H' z)
    (t : Local T α Bt z) (s : Local T α Bz z) (r : Local T α Bzz z) :
    Vector L α (fun a y => Recenter.response (B y) (Bt y) (Bz y) (Bzz y)
      (material (H a y)) (material (H' a y))) z := by
  intro i
  let Q := Profile.first (ALE.testAxis i)
  have q := divide h.mild h.pos s
  have g : Local T α (fun y => (Bz y / B y)^2) z := by
    simp only [sq]
    exact q.mul q
  have p := ((divide h.mild h.pos t).sub (divide h.mild h.pos r)).add g
  exact minus (minus ((h.read (profile Q.step)).mul p)
    ((e.read (profile Q.step)).mul ((Local.const 2).mul q)))
    ((h.read (profile Q.step.step)).mul g)

theorem annular (h : Tested L α B H z) :
    Vector L α (fun a y => Recenter.annular (B y) (material (H a y))) z := by
  intro i
  refine (h.read (leak (ALE.testAxis i))).congr ?_
  filter_upwards [h.area] with y m
  exact fun a => read_leak m.1 _ _

end Ricci5.Transverse
