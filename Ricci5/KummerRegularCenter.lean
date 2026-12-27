import Ricci5.KummerMarkedSites
import Ricci5.EguchiHansonRealGram
import Ricci5.KummerCapacityCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The lift of a marked cone center to the covering torus, and
the cancellation of the cone scale on translated arguments. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Concentration EHMaximum.RealChart Schauder

theorem cone_torus_center {y : Resolved} {b : Tip} {i : Bool} {r : ℝ} {z : C2}
    (h : ConeSite y b i r z) :
    quotientPoint (halfPeriod b + wrap (r • coord z)) = blowdown y := by
  obtain ⟨hr,_,hl,f,rfl,eq⟩ := h
  have lead_ne : lead i z ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) hl))
  have ne : lead i (r • z) ≠ 0 := by
    rw [show lead i (r • z) = r • lead i z by cases i <;> rfl]
    exact smul_ne_zero hr.ne' lead_ne
  change _ = flatParam b i f.val
  rw [← eq,flatParam_encode b i _ ne,← map_smul coord]
  rfl

theorem cone_wrap_translate (b : Tip) {r : ℝ} (v x : E) (hr : 0 < r) :
    halfPeriod b + wrap (r • (v + r⁻¹ • x)) = (halfPeriod b + wrap (r • v)) + wrap x := by
  rw [smul_add,smul_inv_smul₀ hr.ne',FlatHodge.wrap_add,add_assoc]

end Ricci5.Kummer.RealGeometry
