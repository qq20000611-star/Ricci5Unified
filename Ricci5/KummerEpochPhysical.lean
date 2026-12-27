import Ricci5.KummerEpochSolved

/-! # Metric and connection interpretation of the unsmoothed law -/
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

open Kummer.Residual (up)
open Balance (co components traceConn)
open Render (Chart)

omit [FlatShape] in
theorem physical (C : Chart C2 (Fin 3)) (h : z.1 ∈ Ioo 0 T)
    (k : ∀ᶠ y in 𝓝 z, C.Regular T α y) :
    let G := Render.spatial (C.g z)
    let F := Render.spatial (C.ref z)
    let P := C.P T z
    let B := P.spatial.sharp (C.B z)
    (P.spatial.coord G).Metric B ∧
      (fun i j => (C.system T).m i j z) = co C.frame B ∧
      (fun i => (C.system T).b i z) = components C.frame (up P.motion + C.u z -
        traceConn C.frame B (P.spatial.coord F) (P.spatial.sharp (C.D z))) := by
  have r := k.self_of_nhds
  have s : (C.P T z).spatial.Sym := (C.P T z).sym r.symmetric
  have w := (C.P T z).spatial.coord_metric s r.metric
  have o := Render.symbol_law r.axes r.direction T C.B C.R z
  have f := Render.fits (Q:=C.Q) (Z:=C.Z) (R:=C.R) r.axes h r.direction
    (fun i => k.mono fun _ b => b.cycle i) (fun _ _ => Eventually.of_forall fun _ => rfl)
    r.lift w o
  exact ⟨w,o,f.actual (u:=C.u z) (w:=C.drift T) s r.refMetric (fun _ => rfl)⟩

end Ricci5.Epoch
