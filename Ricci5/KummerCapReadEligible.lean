import Ricci5.KummerCapReadBound

/-! # Linearity domains for the lifted tensor and its classical axial derivative -/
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

def Good (T : ℝ) (U : Tensor) := Spatial T (views U) ∧
  ContinuousData T (views U) ∧ ContinuousData T (axial (views U))

theorem good (h : RegularField T α U) (k : Fraction α) : Good T U :=
  ⟨fun a z m l c => (h a z m l c).value.near.self_of_nhdsWithin l,
    fun a z m l c => (h a z m l c).value.zero.cont k,
    fun a z m l c => ((h a z m l c).space 0).zero.cont k⟩

theorem Good.body (h : Good T U) (fit : Collar.Fits S) (m : t ∈ Icc 0 T)
    (b : Tip) (r : ℝ) : Transverse.Eligible (field S b U t r) :=
  (model fit T b U).eligible h.2.1 le_rfl m (overlap fit b U t r)

theorem Good.axial (h : Good T U) (fit : Collar.Fits S) (m : t ∈ Icc 0 T)
    (b : Tip) (r : ℝ) : Transverse.Eligible (slope (field S b U) t r) :=
  ((model fit T b U).slope_model h.1).eligible h.2.2 le_rfl m
    ((model fit T b U).match_slope h.1 m (overlap fit b U t) r)

theorem sub_field (S : ℝ) (b : Tip) (U V : Tensor) (t r : ℝ) :
    field S b (U-V) t r = field S b U t r - field S b V t r := by
  funext d p
  simp only [field,get,Pi.sub_apply,map_sub,smul_sub]

theorem scale_field (S : ℝ) (b : Tip) (U : Tensor) (t r l : ℝ) :
    field S b (l • U) t r = l • field S b U t r := by
  funext d p
  simp only [field,get,Pi.smul_apply,map_smul]
  rw [smul_comm]

end Ricci5.CapRead
