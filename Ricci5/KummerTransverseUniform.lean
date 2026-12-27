import Ricci5.KummerTransversePrepared

/-! # The stationary TT and leakage integrals preserve all first-order family bounds -/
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

def Input (A : Bool → C2 → Form C2) :=
  Match A ∧ VolumeRead.OpenField (material A)

structure Tested (L : Prefixes ι T) (α : ℝ) (B : Field)
    (H : ι → Y → Bool → C2 → Form C2) (z : Y) : Prop where
  control : Controlled L α H z
  mild : Mild T α B z
  pos : 0 < B z
  area : ∀ᶠ y in 𝓝[slab T] z, 0 < B y ∧ Real.sqrt (B y) ≤ 1/144
  input : ∀ᶠ y in 𝓝[slab T] z, ∀ a, y ∈ slab (L.time a) → Input (H a y)

variable [FlatShape]

theorem Tested.read (h : Tested L α B H z) (J : Kernel) :
    Uniform L α (fun a y => J.read (B y) (material (H a y))) z := by
  have r := pick_region (prepared J h.control h.mild h.pos)
  have d : {y | (0 < B y ∧ Real.sqrt (B y) ≤ 1/144) ∧ ∀ a, y ∈ slab (L.time a) → Input (H a y)} ∈
      𝓝[slab T] z := h.area.and h.input
  apply integrate (π:=coords) (F:=fun a y => J.test (B y) (material (H a y))) r d _
    weight_int weight_nn weight_ge
  · intro a y m
    filter_upwards [VolumeRead.ae_chart] with q e
    have p := m.1.1.1
    constructor
    · intro _
      dsimp only
      rw [Kernel.test,sample,BoltFrame.adapted (m.1.2 a m.2).1 p e.1 (side (coords q))]
      rfl
    · exact fun v => J.away p m.1.1.2 e v
  · exact fun a y m => J.measurable m.1.1.1 (m.1.2 a m.2).2

end Ricci5.Transverse
