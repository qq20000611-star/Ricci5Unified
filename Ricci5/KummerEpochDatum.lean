import Ricci5.KummerEpochAlgebra

/-! # Smooth first-order coefficients in the corrected chart -/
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

theorem data_smooth (m : z ∈ region L A) :
    ContDiffAt ℝ ∞ (datum (plate patch A.index)) (param s₀ A z) := by
  let H := plate patch A.index
  let r := param s₀ A z
  have a : ContDiffAt ℝ ∞ (fun p : Param => H.product p.1.1) r :=
    (base_smooth s₀ m).comp r (f:=fun p => p.1.1) contDiffAt_fst.fst
  have k : Positive (H.product r.1.1) := by
    have k := (ready s₀ m).sound.positive_base (u:=line s₀ z)
    rw [Sheet.back_val] at k
    exact k
  have b := (k.dual.smooth ∞).comp r a
  have t := (inverse_smooth s₀ m).comp r (f:=Prod.fst) contDiffAt_fst
  have v (i : Fin 3) : ContDiffAt ℝ ∞ (fun p : Param => H.column i p.1.1) r :=
    (column_smooth s₀ m i).comp r (f:=fun p => p.1.1) contDiffAt_fst.fst
  have d (i : Fin 3) : ContDiffAt ℝ ∞ (fun p : Param => p.2 i) r := by fun_prop
  have g := descend (u:=line s₀ z) (h:=r.1.2) (base_smooth s₀ m)
  have w (i : Fin 3) := descend (u:=line s₀ z) (h:=r.1.2) (column_smooth s₀ m i)
  exact (a.prodMk (g.prodMk contDiffAt_const)).prodMk (((ContDiffAt.sum
    fun i _ => (d i).smul (v i)).neg.prodMk ((ContDiffAt.sum fun i _ =>
      (d i).smul (w i)).neg.prodMk contDiffAt_const)).prodMk (b.prodMk t))

end Ricci5.Epoch
