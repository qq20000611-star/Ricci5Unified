import Ricci5.KummerCapReadTemporal

/-! # Twice differentiating the true moving periods in the axial variable -/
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

open Recenter (Family Plane)
open BoltFrame (Match material)
variable {u : Plane}

namespace Regular
variable (h : Regular T S α P₀ U)
include h

theorem axial_state (b : Tip) (r : ℝ) (m : t ∈ Icc 0 T) :
    let L := record P₀ T S U b
    ∃ D, VolumeRead.Curve (fun r => L.area (t,r)) (fun r => L.z (t,r))
      (fun r => L.field (t,r)) (fun r => L.axial (t,r)) (fun r => L.second (t,r))
      D (L.zz (t,r)) r := by
  let I := Icc (r-1) (r+1)
  have n : I ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  let K : Set Plane := {t} ×ˢ I
  have a : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have k : K ⊆ strip T := by
    rintro ⟨q,w⟩ ⟨e,_⟩
    exact ⟨show q ∈ Icc 0 T from (show q = t from e).symm ▸ m,mem_univ _⟩
  have e := model h.fit T b U
  have f := e.slope_model h.initial.1
  obtain ⟨D,w,y,z,g⟩ := ((h.dominated a k e h.initial.2.1 (fun _ _ => overlap h.fit _ _ _ _)).and
    ((h.dominated a k f h.initial.2.2 (fun _ p => h.mz b (k p).1 _)).and
      ((h.dominated a k (f.slope_model h.second) h.cz (fun _ p => h.mzz b (k p).1 _)).and
        (h.charge a k (h.cont_space b))))).exists
  have l (s : ℝ) := (area_slope h.family h.fraction h.pos m s).differentiableAt.hasDerivAt
  refine ⟨D,?_,?_,(h.twice m r).hasDerivAt⟩
  · filter_upwards [n] with s p
    have j : (t,s) ∈ K := ⟨rfl,p⟩
    exact ⟨w _ j,y _ j,l s,g _ j,fun x _ =>
      material_rate (G:=field S b U t) (e.derivative h.initial.1 m s) x⟩
  filter_upwards [n] with s p
  have j : (t,s) ∈ K := ⟨rfl,p⟩
  exact ⟨y _ j,z _ j,l s,g _ j,fun x _ =>
    material_rate (G:=slope (field S b U) t) (f.derivative h.second m s) x⟩

theorem valid (b : Tip) (m : t ∈ Ioo 0 T) (r : ℝ) :
    (record P₀ T S U b).Regular (t,r) :=
  ⟨⟨(h.family.band _ _).1,h.family.small _ _⟩,h.deck (Ioo_subset_Icc_self m) _ _,
    h.temporal_state b r m,h.axial_state b r (Ioo_subset_Icc_self m)⟩

end Regular

end Ricci5.CapRead
