import Ricci5.KummerAveragingBoundary

/-! # Exact vertical block of a scaled tensor reading -/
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

def sensor (i j : C2) : Form C2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ j).comp
    (ContinuousLinearMap.apply ℝ (C2 →L[ℝ] ℝ) i)

def line (a D₀ σ θ δ : ℝ) (i₀ : Tip) (d₀ : Bool) (P : C2) (U : Tensor) (j : J) (y : Y) :=
  D₀ * Reframe.record a i₀ d₀ U (atTime σ δ y) (Microscope.angle θ δ y) P j

omit [FlatShape] in
theorem line_eval {H : J → Field} (j : J)
    (h : Smooth T (H j) z) :
    HasDerivAt (fun s => H j (z.1,flat (BaseMetric.lateral z.2,s)))
      (ds 0 (H j) z) (BaseMetric.height z.2) := by
  have a : SpatialAt (H j) (z.1,flat (BaseMetric.lateral z.2,BaseMetric.height z.2)) := by
    rw [BaseMetric.split]
    exact h.space.differentiableAt (by norm_num)
  have v := CapRead.vertical_rate a
  rw [BaseMetric.split] at v
  exact v

theorem read (k : Collar.Fits S) (m : radiusSq (dilate a P) ≤ S)
    (U : Tensor) (i₀ : Tip) (d₀ : Bool) (D₀ σ θ δ : ℝ) (i j : C2) (z : Y) :
    block (live (line a D₀ σ θ δ i₀ d₀ P U) z) i j =
    D₀ * CapRead.field S i₀ U (atTime σ δ z) (Microscope.angle θ δ z)
      d₀ (dilate a P) (scale a i) (scale a j) := by
  have e : live (line a D₀ σ θ δ i₀ d₀ P U) z =
      D₀ • Reframe.record a i₀ d₀ U (atTime σ δ z) (Microscope.angle θ δ z) P := rfl
  rw [e,map_smul,smul_apply,smul_apply,smul_eq_mul,
    Reframe.record,block_eq,assign_value,embed_eq,embed_eq,CapLens.apply_frame,CapLens.apply_frame,
    CapRead.field,CapRead.full k m,one_smul]
  rfl

end Ricci5.Averaging
