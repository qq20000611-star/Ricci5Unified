import Ricci5.KummerEpochDecode
import Ricci5.KummerEpochColumns

/-! # Material derivatives of the nonlinear perturbation and total metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Balance (Data Axial)
open Render (Material)
open Upgrade (slide)
open Pencil (along first second ticks data)
variable {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] {f : Spin × C2 → W₀}

variable (s₀ : Solution L l)

theorem variation (m : z ∈ region L A) :
    Material frame (added (stop L) (perturb s₀ A)) z := by
  let V := perturb s₀ A
  have k (y : Y) (d : y ∈ region L A) : ∀ c, Smooth (stop L) (V c) y := (ready s₀ d).smooth
  obtain ⟨h,w⟩ := on_at (k z m)
  have e (i : Ix) : ∀ᶠ t in 𝓝 (0:ℝ), sample V (slide i t z) =
      spatial (onRoom V z.1) (placed.symm (slide i t z).2) :=
    ((Render.tends i z).eventually ((interior L A).openSet.eventually_mem m)).mono
      fun t l => (on_at (k _ l)).2
  change Material frame (added (stop L) V) z
  constructor
  · intro i
    have d := (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (room_rate i z) (by simp)
    unfold added
    rw [w]
    apply d.congr_of_eventuallyEq
    filter_upwards [e i] with t q
    rw [q]
    rfl
  · intro i
    have d := ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (room_rate i z) (by simp)
    unfold added
    rw [w]
    apply d.congr_of_eventuallyEq
    filter_upwards [e i] with t q
    rw [q]
    rfl
  have d : HasDerivAt (fun t => live V (t,z.2)) (timeRate (stop L) V z) z.1 :=
    hasDerivAt_pi.mpr fun j => clock (k z m j) m.1
  apply (decoder.hasFDerivAt.comp_hasDerivAt _ d).congr_of_eventuallyEq
  exact Eventually.of_forall fun _ => Canvas.sample_val _ _

theorem total (m : z ∈ region L A) : Material frame (chart s₀ A).g z := by
  have d := reference s₀ m
  have k := variation s₀ m
  exact ⟨fun i => (d.space i).add (k.space i),fun i => (d.hessian i).add (k.hessian i),
    d.time.add k.time⟩

end Ricci5.Epoch
