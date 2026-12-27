import Ricci5.KummerMongeGauge
import Ricci5.KummerCutoffPotential
import Ricci5.KummerActualDensityRatio
import Ricci5.KummerDeterminantMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At fixed exceptional scale the smooth cutoff potential realizes
the exact volume density ratio. Its total Monge–Ampère mass is constant. -/
noncomputable section
open MeasureTheory
namespace Ricci5.Kummer.RealGeometry
open Forms CanonicalForm

theorem cutoffPotential_monge_density (P Q : BackgroundScale) (a : Q.a = P.a) (y : Resolved) :
    mongeDensity P (cutoffPotential P Q) 1 y = Q.relativeDensity y / P.relativeDensity y := by
  obtain ⟨_,F,_,hp,hq⟩ := common_distinguished_frame P Q y
  have h : y ∈ F.index.active (cutoffHeight P Q) := by
    rcases le_total P.S Q.S with le | le
    · rw [cutoffHeight, max_eq_right le]
      exact hq
    · rw [cutoffHeight, max_eq_left le]
      exact hp
  obtain ⟨c,e⟩ := cutoffPotential_germ a F h
  exact monge_density_of_potentials P Q (cutoffPotential_smooth a) F hp hq e

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem volume_same_cap (P Q : BackgroundScale) (a : Q.a = P.a) :
    (∫ _ : Resolved, (1:ℝ) ∂metricMeasure Q) = ∫ _ : Resolved, (1:ℝ) ∂metricMeasure P := by
  rw [integral_density_change P Q]
  simp only [mul_one, ← cutoffPotential_monge_density P Q a]
  simpa only [one_mul, one_pow] using!
    determinant_total_volume P ⟨cutoffPotential P Q, cutoffPotential_smooth a⟩ 1 1

end Ricci5.Kummer.RealGeometry
