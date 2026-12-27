import Ricci5.KummerAveragingPlate

/-! # Derivative of the vertical block along a moving angular line -/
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

def axis (H : J → Field) (z : Y) : Fibre := fun j => ds 0 (H j) z

omit [FlatShape] in
theorem line_axis (e : ∀ j, Smooth T (H j) z) (i j : C2) :
    HasDerivAt (fun s => block (live H (z.1,flat (BaseMetric.lateral z.2,s))) i j)
      (block (axis H z) i j) (BaseMetric.height z.2) := by
  have h : HasDerivAt (fun s => live H (z.1,flat (BaseMetric.lateral z.2,s)))
      (axis H z) (BaseMetric.height z.2) :=
    hasDerivAt_pi.mpr fun c => line_eval c (e c)
  exact ((sensor i j).comp block).hasFDerivAt.comp_hasDerivAt _ h

theorem read_axis (k : Collar.Fits S) (m : radiusSq (dilate a P) ≤ S)
    (e : CapRead.Good u U) (v : atTime σ δ z ∈ Icc 0 u)
    (l : ∀ j, Smooth T (line a D₀ σ θ δ i₀ d₀ P U j) z) (i j : C2) :
    block (axis (line a D₀ σ θ δ i₀ d₀ P U) z) i j =
    δ * D₀ * CapRead.slope (CapRead.field S i₀ U) (atTime σ δ z) (Microscope.angle θ δ z)
      d₀ (dilate a P) (scale a i) (scale a j) := by
  let w := BaseMetric.height z.2
  let g : ℝ → ℝ := fun s => θ+δ*s
  let L := sensor (scale a i) (scale a j)
  have d : HasDerivAt g δ w := by
    simpa only [mul_one] using (((hasDerivAt_id' w).const_mul δ).const_add θ)
  have h := (CapRead.model k u i₀ U).derivative e.1 v (g w) d₀ (dilate a P)
  have b := ((L.hasFDerivAt.comp_hasDerivAt _ h).scomp w d).const_mul D₀
  rw [smul_eq_mul,←mul_assoc,mul_comm D₀ δ] at b
  apply (line_axis l i j).unique
  refine b.congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [read k m]
  rfl

end Ricci5.Averaging
