import Ricci5.KummerAtlasHeatCover
import Ricci5.KummerAtlasHeatCross

/-! # Locality of the spacetime operator under extension within a chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

theorem same_slice (h : F =ᶠ[𝓝 z] G) :
    slice F z.1 =ᶠ[𝓝 z.2] slice G z.1 :=
  h.comp_tendsto (show Tendsto (fun x => (z.1,x)) (𝓝 z.2) (𝓝 z) from
    continuousAt_const.prodMk_nhds continuousAt_id)

theorem same_time (h : F =ᶠ[𝓝 z] G) :
    (fun t => F (t,z.2)) =ᶠ[𝓝 z.1] (fun t => G (t,z.2)) :=
  h.comp_tendsto (show Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) from
    continuousAt_id.prodMk_nhds continuousAt_const)

theorem same_ds (h : F =ᶠ[𝓝 z] G) (i : Ix) : ds i F =ᶠ[𝓝 z] ds i G := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y e
  rw [ds,ds,(same_slice e).fderiv_eq]

theorem same_rate (h : F =ᶠ[𝓝 z] G) : rate T F =ᶠ[𝓝 z] rate T G := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y e
  exact (same_time e).derivWithin_eq_of_nhds

theorem Smooth.congr (h : Smooth T F z) (e : G =ᶠ[𝓝 z] F) : Smooth T G z :=
  ⟨h.space.congr_of_eventuallyEq (same_slice e),
    h.time.congr_of_eventuallyEq ((same_time e).filter_mono nhdsWithin_le_nhds) e.eq_of_nhds⟩

theorem Smooth.const (c : ℝ) : Smooth T (fun _ => c) z :=
  ⟨contDiffAt_const,differentiableWithinAt_const c⟩

theorem Smooth.comp {g : E → E} (h : Smooth T F (change g z))
    (q : ContDiffAt ℝ 2 g z.2) : Smooth T (fun y => F (change g y)) z :=
  ⟨h.space.comp (f:=g) z.2 q,h.time⟩

theorem Smooth.of_c2 (h : ContDiffAt ℝ 2 F z) : Smooth T F z :=
  ⟨h.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    ((h.comp _ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)).differentiableWithinAt⟩

@[simp] theorem ds_zero (i : Ix) : ds i 0 = 0 := by
  funext z
  change fderiv ℝ (fun _ : E => (0:ℝ)) z.2 (e i) = 0
  simp

@[simp] theorem rate_zero (T : ℝ) : rate T 0 = 0 := by
  funext z
  change derivWithin (fun _ => (0:ℝ)) _ _ = _
  simp

variable {J : Type*} [Fintype J] (q : Coeff J)

theorem Coeff.act_congr {U V : J → Field} (h : ∀ c, U c =ᶠ[𝓝 z] V c) (c : J) :
    q.act T U c z = q.act T V c z := by
  have d (c) (i j : Ix) := (same_ds (same_ds (h c) j) i).eq_of_nhds
  have g (c) (i : Ix) := (same_ds (h c) i).eq_of_nhds
  simp only [act,principal,contract,d,g,(same_rate (T:=T) (h c)).eq_of_nhds,
    fun i => (h i).eq_of_nhds]

@[simp] theorem Coeff.act_zero (T : ℝ) (c : J) : q.act T 0 c z = 0 := by
  simp [act,principal,contract]

end Ricci5.AtlasHeat
