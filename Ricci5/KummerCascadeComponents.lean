import Ricci5.KummerCascadeData

/-! # Continuity of the tests on the product of tensor and phase states -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cascade

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open WaveFront (left right Matches late)
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {B δ s C : ℝ} {n : ℕ} {e : 0 ≤ c+1}
variable {N : Box L c l M B → Tensor} {j₀ : Box L c l M B} {p₀ : Ultrafilter (Box L c l M B)}
variable (q : Prepared L l) (r : B ≤ L.width)
include q r

theorem left_cont (m : t ∈ Ioo (duration L/2) (duration L)) (k : P ∈ A.chart.source)
    {W : Box L c l M B → Tensor} (w : ∀ j, W j ∈ states L c l M) (b : Continuous W) :
    Continuous (fun j => left L l (phase j) (W j) A t P) := by
  refine continuous_iff_ultrafilter.mpr ?_
  intro j p h
  obtain ⟨a,y,g⟩ := q.stage m.2
  have v : Ward.Available p a c M W := Eventually.of_forall fun i => Pond.expanded (w i) y
  exact WaveFront.left_limit q (ball r j) ((phase_cont.tendsto j).mono_left h)
    (Eventually.of_forall (ball r)) v ((b.tendsto j).mono_left h) ⟨(late m).1,g⟩ k

theorem Source.right_cont (d : Source L c l M B N) (m : t ∈ Ico 0 (duration L)) (P : FiveManifold) :
    Continuous (fun j => right L l (phase j) (N j) (t,P)) := by
  refine continuous_iff_ultrafilter.mpr ?_
  intro j p h
  obtain ⟨a,y,g⟩ := q.stage m.2
  have z := d.limit t m j p h
  exact WaveFront.right_limit q (ball r j) ((phase_cont.tendsto j).mono_left h)
    (Eventually.of_forall (ball r)) (a:=a) ⟨m.1,g.le⟩ z (d.regular j _ y)
    (Eventually.of_forall fun i => d.regular i _ y) (point z P)

end Ricci5.Cascade
