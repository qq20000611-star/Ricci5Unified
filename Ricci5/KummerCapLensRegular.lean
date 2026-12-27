import Ricci5.KummerCapLensSlice

/-! # Local regularity and linearity of all lifted components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

@[simp] theorem slice_add (b : Tip) (d : Bool) (U W : Tensor) :
    slice b d (U+W) = slice b d U + slice b d W := by
  funext j z; simp [slice]

@[simp] theorem slice_smul (b : Tip) (d : Bool) (U : Tensor) (r : ℝ) :
    slice b d (r • U) = r • slice b d U := by
  funext j z; simp [slice]

theorem at_site (m : lateral x ∈ affineDomain) (h : height x ∈ a.map.target) (b : Tip) (d : Bool) :
    x ∈ (site b d a).chart.target := by
  simpa only [BaseMetric.split] using place b d m h

theorem nearby (m : lateral x ∈ affineDomain) (h : height x ∈ a.map.target) (b : Tip) (d : Bool) :
    ∀ᶠ y in 𝓝 x, lateral y ∈ affineDomain ∧ height y ∈ a.map.target := by
  filter_upwards [(site b d a).chart.open_target.mem_nhds (at_site m h b d)] with y e
  rw [Site.target,CapRead.site_target] at e
  exact e

theorem second (m : lateral x ∈ affineDomain) (h : RegularField T α U)
    (e : t ∈ Icc 0 T) (j : J) : Second T α (slice b d U j) (t,x) := by
  obtain ⟨a,v⟩ := arc_at (height x)
  refine (h (site b d a) (t,x) (at_site m v b d) e j).congr ?_
  filter_upwards [(continuous_snd.tendsto (t,x)).eventually (nearby m v b d)] with y k
  exact congrFun (agree (b:=b) (d:=d) k.1 k.2 U y.1).symm j

theorem smooth (m : lateral x ∈ affineDomain) (h : RegularField T α U)
    (e : t ∈ Icc 0 T) (j : J) : Smooth T (slice b d U j) (t,x) :=
  (second m h e j).smooth.self_of_nhdsWithin e

theorem positive (m : lateral x ∈ affineDomain) (h : Admissible T α W)
    (e : t ∈ Icc 0 T) : (ProductAtlas.sq (live (slice b d W) (t,x))).PosDef := by
  obtain ⟨a,v⟩ := arc_at (height x)
  rw [agree m v]
  exact (h.point _ (t,x) (at_site m v b d) e).2.1

end Ricci5.CapLens
