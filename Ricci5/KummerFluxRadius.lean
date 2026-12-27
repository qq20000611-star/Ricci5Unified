import Ricci5.KummerCoveringWeight
import Ricci5.KummerCapReadSite
import Ricci5.KummerAxialFamilyAperture

/-! # Comparing weights across the angular coordinate charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ALE (Spin)
open ProductAtlas
open AxialFamily (patch fits)
open BaseMetric (height lateral Good)
variable [FlatShape] {v : Spin} {x y : C2} {r s : ℝ} {P : FiveManifold}
  {A : Site} {b : Tip} {d : Bool}

def charge := 1 + (Real.sqrt (2*patch))⁻¹

theorem charge_ge : 1 ≤ charge :=
  le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem charge_pos : 0 < charge := one_pos.trans_le charge_ge

theorem pays (m : 2 * patch ≤ r) : 1 ≤ charge * Real.sqrt r := by
  have q := Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) fits.pos)
  rw [charge,add_mul,one_mul]
  refine le_add_of_nonneg_of_le (Real.sqrt_nonneg _) ?_
  rw [le_inv_mul_iff₀ q,mul_one]
  exact Real.sqrt_le_sqrt m

theorem currency (x : C2) : Barrier.root (fibreSquare x) = Real.sqrt (radiusSq x) := by
  rw [Barrier.root,show fibreSquare x = radiusSq x^2 from (radiusSq_square x).symm,
    Real.sqrt_sq (radiusSq_nonneg x)]

theorem radius_agrees (b c : Tip) (d f : Bool) (p q : affineDomain)
    (t : chartParam b d p = chartParam c f q) :
    radiusSq p.val = radiusSq q.val := by
  let i := ChartIndex.cap b d
  let j := ChartIndex.cap c f
  let : Nonempty i.domain := CapRead.nonempty b d
  let : Nonempty j.domain := CapRead.nonempty c f
  have m : p.val ∈ i.chart.target := i.chart_target.symm ▸ p.property
  have n : i.chart.symm p.val ∈ j.chart.source := by
    rw [i.chart_symm_param p,show i.param p = j.param q from t]
    exact j.param_mem_source q
  have e := (cap_chart_formula b c d f m n).1
  rw [←(cap_radius_data b d p).2,t,e,(cap_radius_data c f q).2]

theorem coordinates (m : Good patch A P) :
    ∃ q : A.index.domain, q.val = lateral (A.chart P) ∧ A.index.param q = P.1 := by
  have a := ((A.source P).mp m.1).1
  have k := A.plane.map_source a
  rw [A.domain] at k
  let q : A.index.domain := ⟨A.plane P.1,k⟩
  refine ⟨q,(BaseMetric.lateral_at A P).symm,?_⟩
  rw [← @ChartIndex.chart_symm_param _ A.index A.avail q]
  exact A.plane.left_inv a

end Ricci5.Flux
