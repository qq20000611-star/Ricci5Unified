import Ricci5.KummerVolumeLine
import Ricci5.KummerCutoffVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual volume on the entire admissible two-parameter domain.
First enlarge both cutoffs. Independence of cutoff at fixed cap size
then permits using the affine law along one common cutoff slice. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.Kummer.RealGeometry

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

def enlargeCut (P : BackgroundScale) (s : ℝ) (le : P.S ≤ s)
    (fit : 2*s < (coreRadius/2)^2) : BackgroundScale :=
  ⟨P.a,s,P.ha,P.hS.trans_le le,fit,
    P.small.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.hS.le le 2) (by norm_num))⟩

theorem actualVolume_change (P Q : BackgroundScale) :
    actualVolume Q = referenceMass P + (Q.a/P.a)^4 * (actualVolume P-referenceMass P) := by
  have fit : 2 * max P.S Q.S < (coreRadius/2)^2 := by
    rcases le_total P.S Q.S with le | le
    · rw [max_eq_right le]
      exact Q.fit
    · rw [max_eq_left le]
      exact P.fit
  let U := enlargeCut P _ (le_max_left _ _) fit
  let W := enlargeCut Q _ (le_max_right _ _) fit
  have hp : actualVolume U = actualVolume P := volume_same_cap P U rfl
  have hq : actualVolume W = actualVolume Q := volume_same_cap Q W rfl
  have eq := volume_same_cut U W rfl
  rw [hp,hq,referenceMass_eq P U] at eq
  exact eq

def actualRatio (P : BackgroundScale) := massConstant P (metricMeasure P)

theorem actualRatio_eq (P : BackgroundScale) :
    actualRatio P = actualVolume P / referenceMass P := rfl

theorem actualRatio_pos (P : BackgroundScale) : 0 < actualRatio P :=
  div_pos (actualVolume_positive P) (referenceMass_positive P)

theorem actual_volume_law :
    ∃ V k : ℝ, 0 < V ∧ ∀ P : BackgroundScale, referenceMass P = V ∧
      actualVolume P = V*(1+k*P.a^4) ∧ actualRatio P = 1+k*P.a^4 := by
  obtain ⟨r,hr,small⟩ := small_background_scales
  obtain ⟨Q,_,_⟩ := small (r/2) ⟨half_pos hr,half_lt_self hr⟩
  let V := referenceMass Q
  let k := (actualVolume Q - V)/(V*Q.a^4)
  have hv : 0 < V := referenceMass_positive Q
  refine ⟨V,k,hv,?_⟩
  intro P
  have eq : actualVolume P = V * (1 + k*P.a^4) := by
    rw [actualVolume_change Q P]
    change V + (P.a / Q.a)^4 * (actualVolume Q - V) = _
    unfold k
    have h := Q.ha
    field_simp
  refine ⟨referenceMass_eq Q P,eq,?_⟩
  rw [actualRatio_eq,eq,referenceMass_eq Q P]
  exact mul_div_cancel_left₀ _ hv.ne'

end Ricci5.Kummer.RealGeometry
