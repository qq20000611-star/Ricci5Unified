import Ricci5.KummerCapReadObserved

/-! # Uniform domination and differentiability for the time derivative of a moment -/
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

theorem temporal_state (b : Tip) (r : ℝ) (m : t ∈ Ioo 0 T) :
    let L := record P₀ T S U b
    ∃ D, ∀ᶠ s in 𝓝 t, VolumeRead.State (fun t => L.area (t,r)) (fun t => L.t (t,r))
      (fun t => L.field (t,r)) (fun t => L.time (t,r)) D s := by
  obtain ⟨I,c,n,l⟩ := exists_compact_subset isOpen_Ioo m
  let K : Set Plane := I ×ˢ {r}
  have a : IsCompact K := c.prod isCompact_singleton
  have k : K ⊆ strip T := fun _ v => ⟨Ioo_subset_Icc_self (l v.1),mem_univ _⟩
  have e := model h.fit T b U
  obtain ⟨D,w,y,z⟩ := ((h.dominated a k e h.initial.2.1 (fun _ _ => overlap h.fit _ _ _ _)).and
    ((h.dominated a k (e.temporal_model h.time h.pos) h.ct (fun _ p => h.mt b (l p.1) _)).and
      (h.charge a k (h.cont_time b)))).exists
  refine ⟨D,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp n] with s p
  have j : (s,r) ∈ K := ⟨p,rfl⟩
  exact ⟨w _ j,y _ j,h.area_time b (l p) r,z _ j,
    fun x _ => material_rate (G:=fun q => field S b U q r) (e.time_derivative h.time h.pos (l p) r) x⟩

end Regular

end Ricci5.CapRead
