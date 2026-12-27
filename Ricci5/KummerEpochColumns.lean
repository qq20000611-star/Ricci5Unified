import Ricci5.KummerEpochMaterial

/-! # The reference tensor and the three connection vector fields -/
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

theorem base_smooth (m : z ∈ region L A) :
    ContDiffAt ℝ ∞ (plate patch A.index).product (position s₀ z) :=
  Sheet.smooth_product (ready s₀ m).sound.regular

theorem column_smooth (m : z ∈ region L A) (i : Fin 3) :
    ContDiffAt ℝ ∞ ((plate patch A.index).column i) (position s₀ z) := by
  have h := (ready s₀ m).sound.regular.2
  exact h.clm_apply contDiffAt_const

theorem reference (m : z ∈ region L A) : Material frame (chart s₀ A).ref z := by
  have e : (chart s₀ A).ref = evaluate s₀ (plate patch A.index).product := by
    funext y
    change Data.field ((plate patch A.index).back (line s₀ y) (lateral y.2)) _ = _
    unfold Data.field
    rw [Sheet.back_val]
    rfl
  rw [e]
  exact material s₀ m fun _ k => base_smooth s₀ k

theorem column (m : z ∈ region L A) (i : Fin 3) :
    Material frame ((chart s₀ A).R i) z :=
  material s₀ (f:=(plate patch A.index).column i) m fun _ k => column_smooth s₀ k i

theorem symmetric (m : z ∈ region L A) (i : Fin 3) (p q : Room) :
    ((chart s₀ A).R i z).dd p q = ((chart s₀ A).R i z).dd q p :=
  Pencil.symmetric (u:=line s₀ z) (x:=lateral z.2)
    ((column_smooth s₀ m i).of_le (by simp)) p q

end Ricci5.Epoch
