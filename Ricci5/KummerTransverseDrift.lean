import Ricci5.KummerTransversePath

/-! # Boundedness of both reduced projections along an entire admissible strip -/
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

open BaseMetric (Path AdmissiblePeriod period)
variable {P₀ : BaseMetric.Path}

def shift (P₀ : BaseMetric.Path) (T : ℝ) (H H' : Y → Bool → C2 → Form C2) (z : Y) :=
  Recenter.drift (period P₀ z) (rate T (size P₀) z) (ds 0 (size P₀) z)
    (ds 0 (ds 0 (size P₀)) z) (material (H z)) (material (H' z))

def measure (P₀ : BaseMetric.Path) (H : Y → Bool → C2 → Form C2) (z : Y) :=
  Recenter.pick (period P₀ z) (material (H z))

variable [FlatShape] (h : Thin T α P₀) (k : Fraction α) (p₀ : 0 < T) (m : z ∈ slab T)
include h k p₀ m

theorem shift_bound (e : Tested L α (size P₀) H z) (q : Tested L α (size P₀) H' z) :
    Vector L α (fun a => shift P₀ T (H a) (H' a)) z := by
  have l := h.regular_size k p₀ m
  have c := response e q l.time (l.value.one 0) ((l.space 0).one 0)
  exact Vector.rotate (P:=fun a y => Recenter.response (size P₀ y) (rate T (size P₀) y)
    (ds 0 (size P₀) y) (ds 0 (ds 0 (size P₀)) y) (material (H a y)) (material (H' a y)) +
      Recenter.annular (size P₀ y) (material (H a y)))
    (fun i => (c i).add (annular e i)) (h.mild_path k m) (h.at_point z)

omit p₀ in
theorem measure_bound (e : Tested L α (size P₀) H z) :
    Vector L α (fun a => measure P₀ (H a)) z :=
  Vector.rotate (P:=fun a y => Recenter.measure (size P₀ y) (material (H a y)))
    (fun i => e.read (profile (Profile.first (ALE.testAxis i)))) (h.mild_path k m) (h.at_point z)

end Ricci5.Transverse
