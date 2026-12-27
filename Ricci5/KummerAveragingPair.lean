import Ricci5.KummerAveragingEvaluation

/-! # Comparison with the Euler components in the bolt orthonormal frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open VolumeRead (price)
open ALE (rad amp Spin)
variable {a b w s : ℝ} {q : EulerShell} {A B R g₀ : ℕ → ℝ}
    {o : ℕ → EulerShell} {K : Transverse.Kernel}

variable {f₀ : ℕ → Field} {Q : ℕ → Y → Space4 → Mat4} {g d : ℕ → ℝ}

open Tracking (Track)
open VolumeRead (opening Profile)
variable {c l₀ : ℝ}

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open CapScale (dilate)
open BoltFrame (vector point den angle)
variable [FlatShape] {x v : Space4} {j : Fin 4} {d₀ : Bool} {P : C2}

open ProductAtlas
open CapRead (block block_eq embed embed_eq)
open Kummer.Residual (Form)
open Microscope (atTime)
variable {U : Tensor} {H : J → Field} {i₀ : Tip} {u D₀ β δ σ θ S : ℝ}

def vectorAt (a b : ℝ) (q : EulerShell) (d₀ : Bool) (i : Fin 4) :=
  vector d₀ (rad b q.1/radius a q) (unit a q) (Spatial.unit i)

theorem locations (p : 0 < a) (m : coords q ∈ ALE.box) (d : q.1 ≤ S) (d₀ : Bool) :
    radiusSq (dilate (radius a q) (point d₀ (unit a q))) ≤ S := by
  rw [unit,origin (positive p q),radius_at m.1]
  exact d

theorem pairing (p : 0 < a) (m : coords q ∈ ALE.box) (h : 0 < b)
    (d₀ : Bool) (i j : Fin 4) {G : Bool → C2 → Form C2} (k : BoltFrame.Match G) :
    G d₀ (dilate (radius a q) (point d₀ (unit a q)))
      (scale (radius a q) (vectorAt a b q d₀ i))
      (scale (radius a q) (vectorAt a b q d₀ j)) =
    CapTest.adapt b (BoltFrame.material G) (coords q) i j := by
  rw [BoltFrame.adapted k h m.1 d₀,unit,origin (positive p q),vectorAt,vectorAt,
    unit,direction (positive p q),direction (positive p q)]
  rfl

end Ricci5.Averaging
