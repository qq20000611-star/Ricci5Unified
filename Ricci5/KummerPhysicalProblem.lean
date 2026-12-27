import Ricci5.KummerPhysicalSupremum
import Ricci5.KummerUniformHodgeSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A concrete right-hand side test for B2, k = 0. We use normalized
components of the source itself on the physical cubes. The additional
pointwise bound is expressed in the same metric as the equation. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open Schauder
variable {D : Geometry} {u f : OneForm} {t ν α M F : ℝ}

def sourceValues (P : BackgroundScale) (ν : ℝ) (f : OneForm) : RowFamily :=
  fun c => c.values P (-(ν+2)) f

def SourceCharts (P : BackgroundScale) (ν α : ℝ) (f : OneForm) (F : ℝ) : Prop :=
  ForcingBound P (-(ν+1)) α (sourceValues P ν f) F

theorem SourceCharts.smul {P : BackgroundScale} (h : SourceCharts P ν α f F) (ht : 0≤t) :
    SourceCharts P ν α (t • f) (t*F) := by
  intro c r hr hr' ok k
  obtain ⟨v,d⟩ := h c r hr hr' ok k
  have scale (x : E) : sourceValues P ν (t • f) c k x = t * sourceValues P ν f c k x := by
    rw [sourceValues,physical_values_smul]
    rfl
  constructor
  · intro x hx
    rw [scale,abs_mul,abs_of_nonneg ht,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (v x hx) ht
  · intro x hx y hy
    rw [scale,scale,← mul_sub,abs_mul,abs_of_nonneg ht,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (d x hx y hy) ht

structure Problem (D : Geometry) (ν α : ℝ) (u f : OneForm) (F : ℝ) : Prop where
  equation : Equations D u f
  smooth : SmoothInCharts u
  bounded : ∃ M, atWeight D ν u M
  nonneg : 0 ≤ F
  source : atWeight D (ν+2) f F
  charts : SourceCharts D.scale ν α f F

theorem Problem.smul (h : Problem D ν α u f F) (ht : 0≤t) :
    Problem D ν α (t • u) (t • f) (t*F) := by
  obtain ⟨B,b⟩ := h.bounded
  exact ⟨h.equation.smul t,h.smooth.smul t,⟨_,h.equation.scale_bound ht b⟩,
    mul_nonneg ht h.nonneg,h.equation.scale_bound ht h.source,h.charts.smul ht⟩

theorem Problem.enlarge (h : Problem D ν α u f F) (hm : F ≤ M) :
    Problem D ν α u f M :=
  ⟨h.equation,h.smooth,h.bounded,h.nonneg.trans hm,fun y => (h.source y).trans hm,
    ForcingBound.mono h.charts hm⟩

theorem Problem.normalize (h : Problem D ν α u f F) {ε : ℝ} (he : 0 < ε)
    {p : Resolved} (hp : ε⁻¹ * F < size D.scale ν D.energy u p) :
    ∃ v w : OneForm, Problem D ν α v w ε ∧ atWeight D ν v 1 ∧
      ∃ y, 1/2 ≤ size D.scale ν D.energy v y := by
  have pos : 0 < size D.scale ν D.energy u p :=
    (mul_nonneg (inv_nonneg.mpr he.le) h.nonneg).trans_lt hp
  let S := supSize D ν u
  have upper : atWeight D ν u S := sup_bound h.bounded
  have hS : 0 < S := pos.trans_le (upper p)
  have ht := inv_pos.mpr hS
  have hF : S⁻¹ * F ≤ ε := by
    rw [← div_eq_inv_mul,div_le_iff₀ hS,mul_comm]
    rw [← div_eq_inv_mul,div_lt_iff₀ he] at hp
    exact hp.le.trans (mul_le_mul_of_nonneg_right (upper p) he.le)
  refine ⟨_,_,(h.smul ht.le).enlarge hF,?_,?_⟩
  · simpa only [inv_mul_cancel₀ hS.ne'] using! h.equation.scale_bound ht.le upper
  · obtain ⟨y,hy⟩ := near_sup pos
    refine ⟨y,?_⟩
    rw [h.equation.size_smul ht.le,← div_eq_inv_mul,le_div_iff₀ hS]
    change S/2 < _ at hy
    linarith

end Physical
end Ricci5.Kummer.Concentration
