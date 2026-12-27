import Ricci5.KummerTransverseLinearity

/-! # A coordinate expression for the commutator in the common stationary measure -/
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

variable {G A' G' : Bool → C2 → Form C2} {t s r₀ : ℝ}

def rawSide (b t s r₀ : ℝ) (A G : Bool → C2 → Form C2) (i : Fin 3) : ℝ :=
  let u := ALE.testAxis i
  let Q := Profile.first u
  (t/b-r₀/b+(s/b)^2)*(profile Q.step).read b (material A) -
    2*(s/b)*(profile Q.step).read b (material G) -
    (s/b)^2*(profile Q.step.step).read b (material A) + (leak u).read b (material A)

theorem drift_eq (l : Mark.Band ξ) :
    Recenter.drift ξ t s r₀ (material A) (material G) =
      rotation ξ (rawSide (magnitude ξ) t s r₀ A G) := by
  change Recenter.rotate _ _ = Recenter.rotate _ _
  congr 1
  funext i
  simp only [rawSide,read_profile,read_leak l.pos]
  rfl

theorem drift_scale (l : Mark.Band ξ) (l₀ : ℝ) :
    Recenter.drift ξ t s r₀ (material (l₀ • A)) (material (l₀ • G)) =
      l₀ • Recenter.drift ξ t s r₀ (material A) (material G) := by
  rw [drift_eq l,drift_eq l,←map_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply,rawSide,material_scale,Kernel.scale,smul_eq_mul]
  ring

variable [FlatShape]

theorem drift_sub (l : Mark.Band ξ) (q : Mark.scale ξ ≤ 1/144)
    (a : Eligible A) (g : Eligible G) (a' : Eligible A') (g' : Eligible G') :
    Recenter.drift ξ t s r₀ (material (A-A')) (material (G-G')) =
      Recenter.drift ξ t s r₀ (material A) (material G) -
      Recenter.drift ξ t s r₀ (material A') (material G') := by
  rw [drift_eq l,drift_eq l,drift_eq l,←map_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply,rawSide,Kernel.sub _ a a' l.pos q,Kernel.sub _ g g' l.pos q]
  ring

end Ricci5.Transverse
