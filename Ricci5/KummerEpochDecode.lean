import Ricci5.KummerEpochMotion

/-! # Decoding symmetric components and removing the origin shift -/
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

def decoder : Fibre →L[ℝ] Form Room := LinearMap.toContinuousLinearMap {
  toFun := decode
  map_add' := by
    intro h k
    have j : build (h+k) = build h + build k := by
      apply Spatial.ext
      intro a
      apply Spatial.ext
      intro b
      simp only [add_apply,build_unit,Pi.add_apply]
    rw [decode,j]
    rfl
  map_smul' := by
    intro r h
    have j : build (r • h) = r • build h := by
      apply Spatial.ext
      intro a
      apply Spatial.ext
      intro b
      simp only [smul_apply,build_unit,Pi.smul_apply]
    rw [decode,j]
    rfl
}

def onRoom (V : J → Field) (t : ℝ) := Relabel.field tangent (ProductAtlas.field V t)
def added (T : ℝ) (V : J → Field) (z : Y) :=
  Data.field (sample V z) (decode (timeRate T V z))

omit [FlatShape] in
theorem on_at (k : ∀ c, Smooth T (V c) z) :
    ContDiffAt ℝ 2 (onRoom V z.1) (placed.symm z.2) ∧
    sample V z = spatial (onRoom V z.1) (placed.symm z.2) := by
  have e : Canvas.recenter (height z.2) (0,lateral z.2) = placed.symm z.2 := by
    rw [Canvas.center]
    rfl
  have u := Relabel.smooth (Canvas.original k)
  unfold Canvas.sample
  rw [Canvas.section_eq,Canvas.offset_spatial u,e]
  rw [e] at u
  exact ⟨u,rfl⟩

omit [FlatShape] in
theorem room_rate (i : Ix) (z : Y) :
    HasDerivAt (fun t => placed.symm (slide i t z).2) (frame.e i) 0 := by
  simp only [room_step]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (frame.e i)).const_add (placed.symm z.2)

end Ricci5.Epoch
