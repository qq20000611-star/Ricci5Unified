import Ricci5.KummerEpochParameters

/-! # Smooth entries and inverse matrices as functions of the live fields -/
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

def metric (H : Sheet C2) (p : BundlePoint) : Form Room := H.product p.1 + decoder p.2

theorem value_eq (A : Site) (z : Y) :
    ((chart s₀ A).g z).x = metric (plate patch A.index) (bundle s₀ A z) := by
  change ((plate patch A.index).back (line s₀ z) (lateral z.2)).val +
    (sample (perturb s₀ A) z).val = _
  rw [Sheet.back_val,Canvas.sample_val]
  rfl

theorem matrix_eq (A : Site) (z : Y) :
    (chart s₀ A).B z = (metric (plate patch A.index) (bundle s₀ A z)).inverse :=
  congrArg ContinuousLinearMap.inverse (value_eq s₀ A z)

theorem metric_smooth (m : z ∈ region L A) :
    ContDiffAt ℝ ∞ (metric (plate patch A.index)) (bundle s₀ A z) :=
  ((base_smooth s₀ m).comp (bundle s₀ A z) (f:=Prod.fst) contDiffAt_fst).add
    (decoder.contDiff.contDiffAt.comp _ contDiffAt_snd)

theorem inverse_smooth (m : z ∈ region L A) :
    ContDiffAt ℝ ∞ (fun p => (metric (plate patch A.index) p).inverse) (bundle s₀ A z) := by
  have p : Positive (metric (plate patch A.index) (bundle s₀ A z)) := by
    rw [← value_eq]
    exact definite s₀ m
  exact (p.dual.smooth ∞).comp _ (metric_smooth s₀ m)

theorem coeff (m : z ∈ region L A) (i j : Ix) :
    Second (stop L) L.p.α (Render.element frame (chart s₀ A).g i j) z := by
  apply (regular s₀ m (φ:=fun p => metric (plate patch A.index) p (frame.e i) (frame.e j))
    (((metric_smooth s₀ m).clm_apply contDiffAt_const).clm_apply contDiffAt_const)).congr
  exact Eventually.of_forall fun y => by simp only [Function.comp_apply,Render.element,value_eq]

theorem dual (m : z ∈ region L A) (i j : Ix) :
    Second (stop L) L.p.α ((chart s₀ A).M i j) z := by
  have a := (inverse_smooth s₀ m).clm_apply (contDiffAt_const (c:=frame.l j))
  have d := (frame.l i).contDiff.contDiffAt.comp _ a
  apply (regular s₀ m d).congr
  exact Eventually.of_forall fun y => congrArg (fun Q : Sharp Room =>
    frame.l i (Q (frame.l j))) (matrix_eq s₀ A y).symm

theorem cycle (m : z ∈ region L A) (i : Fin 3) (j : Ix) :
    Second (stop L) L.p.α ((chart s₀ A).Z i j) z := by
  have d := (column_smooth s₀ m i).comp (bundle s₀ A z) (f:=Prod.fst) contDiffAt_fst
  exact regular s₀ m ((Balance.side frame j).contDiff.contDiffAt.comp _ d)

end Ricci5.Epoch
