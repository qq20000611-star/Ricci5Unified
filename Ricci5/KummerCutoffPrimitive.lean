import Ricci5.KummerKahlerBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Changing the cutoff at fixed exceptional period alters the cap
potential by a radial function. Normalizing the additive constant at
the larger gluing radius makes the difference vanish on the exterior. -/
noncomputable section
open Set
namespace Ricci5.Kummer.RealGeometry
open CapMetric CanonicalForm Radial

def cutoffHeight (P Q : BackgroundScale) := max P.S Q.S

def cutoffConstant (P Q : BackgroundScale) :=
  boltPrimitive Q.a Q.S ((2*cutoffHeight P Q)^2) -
    boltPrimitive P.a P.S ((2*cutoffHeight P Q)^2)

def cutoffDifference (P Q : BackgroundScale) (t : ℝ) :=
  boltPrimitive Q.a Q.S t - boltPrimitive P.a P.S t - cutoffConstant P Q

theorem cutoffHeight_fit (P Q : BackgroundScale) :
    2*cutoffHeight P Q < (coreRadius/2)^2 := by
  rcases le_total P.S Q.S with h|h
  · rw [cutoffHeight,max_eq_right h]
    exact Q.fit
  · rw [cutoffHeight,max_eq_left h]
    exact P.fit

theorem cutoffDifference_zero {P Q : BackgroundScale} (a : Q.a = P.a)
    {x : ℝ} (h : 2*cutoffHeight P Q ≤ x) : cutoffDifference P Q (x^2) = 0 := by
  have hp : 0 ≤ 2*cutoffHeight P Q :=
    mul_nonneg (by norm_num) (P.hS.le.trans (le_max_left _ _))
  have hx := pow_le_pow_left₀ hp h 2
  have cp := boltSlope_continuous P.ha P.hS
  have cq := boltSlope_continuous Q.ha Q.hS
  rw [cutoffDifference,cutoffConstant,sub_sub_sub_comm,sub_eq_zero]
  unfold boltPrimitive
  rw [intervalIntegral.integral_interval_sub_left (cq.intervalIntegrable _ _)
        (cq.intervalIntegrable _ _),
      intervalIntegral.integral_interval_sub_left (cp.intervalIntegrable _ _)
        (cp.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx] at ht
  have bound : 2*cutoffHeight P Q ≤ Real.sqrt t := by
    simpa only [Real.sqrt_sq hp] using Real.sqrt_le_sqrt ht.1
  have left : 2*P.S ≤ Real.sqrt t :=
    (mul_le_mul_of_nonneg_left (le_max_left P.S Q.S) (by norm_num : (0:ℝ) ≤ 2)).trans bound
  have right : 2*Q.S ≤ Real.sqrt t :=
    (mul_le_mul_of_nonneg_left (le_max_right P.S Q.S) (by norm_num : (0:ℝ) ≤ 2)).trans bound
  simp only [boltSlope,rootMomentum,a,cutoff_outer ((le_div_iff₀ P.hS).mpr left),
    cutoff_outer ((le_div_iff₀ Q.hS).mpr right)]

theorem cutoffDifference_cap {P Q : BackgroundScale} (a : Q.a = P.a) (p : C2) :
    cutoffDifference P Q (radiusSq p ^ 2) =
      capPotential Q.a Q.S p - capPotential P.a P.S p - cutoffConstant P Q := by
  rw [cutoffDifference,radiusSq_square,capPotential,capPotential,a,add_sub_add_left_eq_sub]
  rfl

end Ricci5.Kummer.RealGeometry
