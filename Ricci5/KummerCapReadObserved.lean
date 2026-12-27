import Ricci5.KummerCapReadRate

/-! # Uniform domination of the moving integrands on a compact subset of the cylinder -/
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

theorem dominated {K : Set Plane} (a : IsCompact K) (k : K ⊆ strip T)
    (d : Model T S b R F) (c : ContinuousData T R)
    (g : ∀ u ∈ K, Match (F u.1 u.2)) :
    ∀ᶠ D : ℝ in atTop, ∀ u ∈ K, VolumeRead.Paid (area P₀ u.1 u.2)
      (material (F u.1 u.2)) D := by
  have y : Transverse.Observed K (fun u => area P₀ u.1 u.2) (fun u => F u.1 u.2) := by
    refine ⟨(area_cont h.family h.fraction h.pos).mono k,
      fun u m => ⟨(h.family.band _ _).pos,h.family.small _ _,g u m⟩,?_⟩
    intro j p m
    exact d.cont c le_rfl (t:=fun q : Plane × C2 => q.1.1) (r:=fun q => q.1.2)
      (p:=Prod.snd) m (fun _ v => (k v.1).1)
      (continuous_fst.fst.continuousWithinAt) (continuous_fst.snd.continuousWithinAt)
      continuous_snd.continuousWithinAt j
  obtain ⟨M,_,l⟩ := y.paid a
  filter_upwards [eventually_ge_atTop M] with D e u m
  have i := l u m
  refine ⟨i.pos,i.cost.trans e,i.regular,fun x j b q w => ?_⟩
  exact (i.bound x j b q w).trans (div_le_div_of_nonneg_right e (ALE.rad_pos i.pos _).le)

theorem charge {K : Set Plane} (a : IsCompact K) (k : K ⊆ strip T)
    {g : Plane → ℝ} (c : ContinuousOn g (strip T)) :
    ∀ᶠ D : ℝ in atTop, ∀ u ∈ K, |g u / area P₀ u.1 u.2| ≤ D := by
  obtain ⟨C,d⟩ := h.cost a k c
  filter_upwards [eventually_ge_atTop C] with D e u m
  exact (d u m).trans e

end Regular

end Ricci5.CapRead
