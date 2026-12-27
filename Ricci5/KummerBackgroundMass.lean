import Ricci5.KummerBackgroundGeometry
import Ricci5.KummerRealWeight
import Ricci5.KummerWeightedMaximum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the actual background the physical Legendre supremum equals the
previous Hermitian dual square. In particular every continuous section
automatically has a finite weighted supremum at any fixed scale. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

theorem energy_pos (P : BackgroundScale) (y : Resolved) {v : SurfaceTangent y} (hv : v≠0) :
    0<P.energy y v := by
  have h := P.metric_positive y hv
  rwa [P.metric_diagonal,Complex.ofReal_re] at h

theorem energy_zero (P : BackgroundScale) (y : Resolved) : P.energy y 0=0 := by
  simpa using! energy_complex_smul P y 0 0

theorem legendre (P : BackgroundScale) (u : OneForm) (y : Resolved) :
    sSup (range (fun w => 2*(u y w).re - P.energy y w)) = dualSquare P y (u y) := by
  let D := dualSquare P y (u y)
  let J := fun w => 2*(u y w).re - P.energy y w
  have dh : 0≤D := dual_nonneg _ _ _
  have zero : 0 ∈ range J := ⟨0,by simp [J,energy_zero]⟩
  have upper (v : SurfaceTangent y) : J v ≤ D := by
    have test := (real_dual_test P y (u y) dh).mp le_rfl v
    have nn : 0≤P.energy y v := by
      by_cases hv : v=0
      · rw [hv,energy_zero]
      · exact (energy_pos _ _ hv).le
    unfold J
    by_contra! bad
    nlinarith [sq_nonneg (D-P.energy y v),mul_self_lt_mul_self
      (add_nonneg dh nn) (show D+P.energy y v < 2*(u y v).re by linarith)]
  have H : ∀ a∈range J, a≤D := by rintro _ ⟨v,rfl⟩; exact upper v
  have bound : BddAbove (range J) := ⟨D,H⟩
  refine le_antisymm (csSup_le ⟨0,zero⟩ H)
    ((real_dual_test P y (u y) (le_csSup bound zero)).mpr ?_)
  intro v
  by_cases hv : v=0
  · simp [hv,energy_zero]
  have pe := energy_pos P y hv
  let r := (u y v).re / P.energy y v
  have h : J ((r:ℂ) • v) ≤ sSup (range J) := le_csSup bound (mem_range_self _)
  have id : J ((r:ℂ) • v) * P.energy y v = ((u y v).re)^2 := by
    simp only [J,map_smul,smul_eq_mul,Complex.re_ofReal_mul,energy_complex_smul,
      Complex.normSq_ofReal,r]
    field_simp [pe.ne']
    ring
  rw [← id]
  exact mul_le_mul_of_nonneg_right h pe.le

theorem size_squared (P : BackgroundScale) (ν : ℝ) (u : OneForm) (y : Resolved) :
    size P ν P.energy u y ^ 2 = FibreWeight.mass P (-ν) u y := by
  have hp := (fourth_pos P.ha y).le
  rw [size,length,legendre,mul_pow,Real.sq_sqrt (dual_nonneg _ _ _),
    ← Real.rpow_mul_natCast hp,FibreWeight.mass,neg_div,Real.rpow_neg hp,div_inv_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem weight_finite (P : BackgroundScale) (ν : ℝ) {u : OneForm} (h : ContinuousInCharts u) :
    ∃ M, atWeight (geometry P) ν u M := by
  obtain ⟨y,hy⟩ := mass_maximum P (-ν) h
  refine ⟨size P ν P.energy u y,?_⟩
  intro z
  have hs : 0 ≤ size P ν P.energy u y := size_nonneg (geometry P) ν u y
  have le := hy z
  rw [← size_squared,← size_squared] at le
  change size P ν P.energy u z ≤ size P ν P.energy u y
  nlinarith

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
