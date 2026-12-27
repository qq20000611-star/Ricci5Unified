import Ricci5.KummerParcelSequence
import Ricci5.KummerTrackingFactors

/-! # Hölder convergence from a finite frame of linear tests -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Parcel

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}

open Tracking
open Spatial (unit)
variable {T α : ℝ} {D : ℕ → J → Field}

omit [FlatShape] in
theorem trace {f : ℕ → Field} (h : Controlled p T α f z) (k : Fraction α) (m : z ∈ slab T) :
    ∃ b, Track p T α f z b :=
  ⟨_,Tracking.scalar h (h.converges m k.pos)⟩

omit [FlatShape] in
theorem linear {B X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {A : Type} [Fintype A]
    (a : Kummer.Residual.Frame X A) {u : ℕ → Y → X →L[ℝ] B}
    (k : ∀ i, ∃ b, Track p T α (fun n y => u n y (a.e i)) z b) :
    ∃ b, Track p T α u z b := by
  let f (v : A → B) := ∑ i, (a.l i).smulRight (v i)
  have s : ContDiff ℝ 1 f := ContDiff.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ X B (a.l i)).contDiff.comp (contDiff_apply ℝ B i)
  have j (b : X →L[ℝ] B) : f (fun i => b (a.e i)) = b := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [f,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      map_sum,map_smul] using congrArg b (a.expand x)
  choose b h using k
  have g := Tracking.pi (H:=fun i z l => u i z (a.e l)) (b:=b) h
  exact ⟨_,(g.comp s.contDiffAt).congr (Eventually.of_forall fun _ => j _) rfl⟩

omit [FlatShape] in
theorem assemble {f : ℕ → Y → Fibre}
    (k : ∀ j, Controlled p T α (fun i y => f i y j) z) (q : Fraction α) (m : z ∈ slab T) :
    ∃ b, Track p T α (fun i y => build (f i y)) z b := by
  apply linear (Spatial.standard 5)
  intro a
  apply linear (Spatial.standard 5)
  intro b
  change ∃ d, Track p T α (fun i y => build (f i y) (unit a) (unit b)) z d
  simp only [build_unit]
  exact trace (k _) q m

end Ricci5.Parcel
