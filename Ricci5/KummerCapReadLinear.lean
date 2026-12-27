import Ricci5.KummerCapReadEligible

/-! # The actual feedback moments are real linear on the classical domain -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

variable {V : Tensor} (fit : Collar.Fits S) (h : Good T U) (k : Good T V) (m : t ∈ Icc 0 T)
include fit h m

include k in
theorem slope_sub (b : Tip) (r : ℝ) :
    slope (field S b (U-V)) t r = slope (field S b U) t r - slope (field S b V) t r := by
  funext d p
  simp only [slope,sub_field,Pi.sub_apply]
  exact (((model fit T b U).derivative h.1 m r d p).sub
    ((model fit T b V).derivative k.1 m r d p)).deriv

theorem slope_scale (b : Tip) (r l : ℝ) :
    slope (field S b (l • U)) t r = l • slope (field S b U) t r := by
  funext d p
  simp only [slope,scale_field,Pi.smul_apply]
  exact (((model fit T b U).derivative h.1 m r d p).const_smul l).deriv

include k in
theorem moment_sub (q : Transverse.Thin T α P₀) (b : Tip) (x : Circle) :
    moment P₀ T S (U-V) b t x = moment P₀ T S U b t x - moment P₀ T S V b t x := by
  unfold moment atLift
  rw [sub_field,slope_sub fit h k m]
  exact Transverse.drift_sub (q.band _ _) (q.small _ _) (h.body fit m b _) (h.axial fit m b _)
    (k.body fit m b _) (k.axial fit m b _)

theorem moment_scale (q : Transverse.Thin T α P₀) (b : Tip) (x : Circle) (l : ℝ) :
    moment P₀ T S (l • U) b t x = l • moment P₀ T S U b t x := by
  unfold moment atLift
  rw [scale_field,slope_scale fit h m]
  exact Transverse.drift_scale (q.band _ _) l

end Ricci5.CapRead
