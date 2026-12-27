import Ricci5.KummerAveragingPair

/-! # Euler components and their axial derivatives in the measured basis -/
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

theorem first (k : Collar.Fits S) (p : 0 < a) (m : coords q ∈ ALE.box)
    (d : q.1 ≤ S) (v : 0 < b) (i j : Fin 4)
    (h : BoltFrame.Match (CapRead.field S i₀ U (atTime σ δ z) (Microscope.angle θ δ z))) :
    block (live (line (radius a q) D₀ σ θ δ i₀ d₀ (point d₀ (unit a q)) U) z)
      (vectorAt a b q d₀ i) (vectorAt a b q d₀ j) = D₀ *
    CapTest.adapt b (BoltFrame.material (CapRead.field S i₀ U (atTime σ δ z)
      (Microscope.angle θ δ z))) (coords q) i j := by
  rw [read k (locations p m d d₀),pairing p m v d₀ i j h]

theorem second (k : Collar.Fits S) (p : 0 < a) (m : coords q ∈ ALE.box)
    (d : q.1 ≤ S) (v : 0 < b) (i j : Fin 4)
    (u₀ : CapRead.Good u U) (t₀ : atTime σ δ z ∈ Icc 0 u)
    (l : ∀ j, Smooth T (line (radius a q) D₀ σ θ δ i₀ d₀ (point d₀ (unit a q)) U j) z) :
    block (axis (line (radius a q) D₀ σ θ δ i₀ d₀ (point d₀ (unit a q)) U) z)
      (vectorAt a b q d₀ i) (vectorAt a b q d₀ j) = δ * D₀ *
    CapTest.adapt b (BoltFrame.material (CapRead.slope (CapRead.field S i₀ U) (atTime σ δ z)
      (Microscope.angle θ δ z))) (coords q) i j := by
  rw [read_axis k (locations p m d d₀) u₀ t₀ l,
    pairing p m v d₀ i j (u₀.axial k t₀ i₀ _).1]

end Ricci5.Averaging
