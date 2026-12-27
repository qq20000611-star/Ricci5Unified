import Ricci5.KummerAveragingSlope

/-! # Uniform evaluation on converging vectors of the vertical block -/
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

variable {V : ℕ → Y → Fibre} {G : ℕ → J → Field}
    {X₀ Y₀ : ℕ → Y → C2} {X₁ Y₁ : C2}

omit [FlatShape] in
theorem eval (h : z ∈ slab T) (k : Fraction α)
    (d : ∀ j, Controlled p T α (fun n y => V n y j) z)
    (u : Track p T α X₀ z X₁) (s : Track p T α Y₀ z Y₁) :
    Controlled p T α (fun n y => block (V n y) (X₀ n y) (Y₀ n y)) z := by
  let W := fun j => Cylinder.limit (p : Filter ℕ) (fun n y => V n y j) z
  have v : Track p T α V z W := by
    apply Tracking.pi
    intro j
    exact Tracking.scalar (d j) ((d j).joint_of_tendsto
      (F:=Cylinder.limit (p : Filter ℕ) (fun n y => V n y j)) h k.pos ((d j).point h))
  let f := fun x : (Fibre × C2) × C2 => block x.1.1 x.1.2 x.2
  have a : ContDiff ℝ 1 f := by unfold f; fun_prop
  exact (((v.prod u).prod s).comp a.contDiffAt).control

omit [FlatShape] in
theorem both (h : z ∈ slab T) (k : Fraction α)
    (d : ∀ j, JetBound p T α (fun n => G n j) z)
    (u : Track p T α X₀ z X₁) (s : Track p T α Y₀ z Y₁) :
    Controlled p T α (fun n y => block (live (G n) y) (X₀ n y) (Y₀ n y)) z ∧
    Controlled p T α (fun n y => block (axis (G n) y) (X₀ n y) (Y₀ n y)) z :=
  ⟨eval (V:=fun n => live (G n)) h k (fun j => (d j).lower.value.drop k.pos k.lt.le) u s,
   eval (V:=fun n => axis (G n)) h k (fun j => (d j).lower.first 0) u s⟩

end Ricci5.Averaging
