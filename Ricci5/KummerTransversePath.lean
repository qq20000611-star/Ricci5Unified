import Ricci5.KummerTransverseResponse
import Ricci5.KummerBaseMetricExtended

/-! # The area and its true parabolic jet along the admissible circle path -/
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

def size (P₀ : BaseMetric.Path) : Field := magnitude ∘ period P₀

structure Thin (T α : ℝ) (P₀ : BaseMetric.Path) : Prop extends AdmissiblePeriod T α P₀ where
  small : ∀ t u, ALE.radius (P₀ t u) ≤ 1/144

namespace Thin
variable (h : Thin T α P₀)
include h

theorem at_point (z : Y) : Mark.Band (period P₀ z) := h.band _ _
theorem narrow (z : Y) : Recenter.Small (period P₀ z) := ⟨(h.at_point z).1,h.small _ _⟩
theorem pos (z : Y) : 0 < size P₀ z := (h.at_point z).pos

theorem regular_size (k : Fraction α) (p : 0 < T) (m : z ∈ slab T) :
    Second T α (size P₀) z :=
  Calculus.second k p (F:=fun i z => period P₀ z i) (φ:=magnitude)
    (h.regular _ m) ((ALE.regular.area (h.at_point z).1).of_le (by simp))

theorem mild_path (k : Fraction α) (m : z ∈ slab T) : Mild T α (period P₀) z :=
  Mild.pi (g:=fun i z => period P₀ z i) fun i =>
    ProductAtlas.mild k (h.regular z m i).value.zero

theorem tested (k : Fraction α) (p : 0 < T) (m : z ∈ slab T) (e : Controlled L α H z)
    (u : ∀ᶠ y in 𝓝[slab T] z, ∀ a, y ∈ slab (L.time a) → Input (H a y)) :
    Tested L α (size P₀) H z :=
  ⟨e,ProductAtlas.mild k (h.regular_size k p m).value.zero,h.pos z,
    Eventually.of_forall fun y => ⟨h.pos y,h.small _ _⟩,u⟩

end Thin

end Ricci5.Transverse
