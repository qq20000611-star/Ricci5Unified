import Ricci5.KummerEpochTotal
import Ricci5.KummerCalculusSpacetime

/-! # Finite-dimensional smooth dependence and second parabolic regularity -/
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

abbrev BundlePoint := (Spin × C2) × Fibre
abbrev Param := BundlePoint × Spin

def bundle (s₀ : Solution L l) (A : Site) (z : Y) : BundlePoint :=
  (position s₀ z,live (perturb s₀ A) z)
def param (s₀ : Solution L l) (A : Site) (z : Y) : Param :=
  (bundle s₀ A z,(line s₀ z).slope)
def extract (r : ((Fin 3 ⊕ J) → ℝ) × E) : BundlePoint :=
  ((fun i => r.1 (.inl i),lateral r.2),fun i => r.1 (.inr i))

omit [FlatShape] in
theorem extract_smooth : ContDiff ℝ ∞ extract := by
  have k := Canvas.lateral_smooth
  unfold extract
  exact ((contDiff_pi.mpr fun i => by fun_prop).prodMk
    (k.comp contDiff_snd)).prodMk (contDiff_pi.mpr fun i => by fun_prop)

variable (s₀ : Solution L l)

theorem regular (m : z ∈ region L A) {φ : BundlePoint → ℝ}
    (d : ContDiffAt ℝ ∞ φ (bundle s₀ A z)) :
    Second (stop L) L.p.α (φ ∘ bundle s₀ A) z := by
  let F := Sum.elim (phase s₀) (perturb s₀ A)
  have k : ∀ i, Second (stop L) L.p.α (F i) z :=
    Calculus.combine (fun i => (phase_data s₀ m i).1) (fields s₀ m)
  have t : ContDiffAt ℝ ∞ (φ ∘ extract) (Calculus.vec F z,z.2) :=
    ContDiffAt.comp _ (g:=φ) (f:=extract) d extract_smooth.contDiffAt
  exact Calculus.spatial_post L.p.holder (positive L) k (f:=φ ∘ extract) (t.of_le (by simp))

end Ricci5.Epoch
