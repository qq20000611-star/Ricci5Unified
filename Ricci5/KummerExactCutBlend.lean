import Ricci5.KummerExactCutLoss

/-! # Two exact moment conditions from three concentric cutoffs -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.ExactCut

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

theorem preserve {f : ℝ → ℝ} (h : 0 < R) (q : a ≤ R/2) (j : IntegrableOn f (Ioi a))
    (d : ∀ r, f (2*r) = D/2 * f r) (k : D = 1/16 ∨ D = 1/256) :
    IntegrableOn (fun r => mask R r * f r) (Ioi a) ∧
    (∫ r in Ioi a, mask R r * f r) = ∫ r in Ioi a, f r := by
  have m := (lost_integrable j R).const_mul (1/3825)
  have n := (lost_integrable j (2*R)).const_mul (-272/3825)
  have p := (lost_integrable j (2*(2*R))).const_mul (4096/3825)
  have e : (fun r => mask R r * f r) =
      fun r => f r - ((1/3825 * lost R f r + -272/3825 * lost (2*R) f r) +
        4096/3825 * lost (2*(2*R)) f r) := by
    funext r
    rw [mask_eq,blend,lost,lost,lost,show 2*(2*R) = 4*R by ring]
    ring
  rw [e]
  refine ⟨j.sub ((m.add n).add p),?_⟩
  erw [integral_sub j ((m.add n).add p),integral_add (m.add n) p,integral_add m n,
    integral_const_mul,integral_const_mul,integral_const_mul,
    doubled (by positivity : 0 < 2*R) (by linarith) d,doubled h q d]
  rcases k with rfl|rfl <;> ring

theorem energy (ha : 0 < a) (q : a ≤ R/2) :
    IntegrableOn (fun r => mask R r * radialEnergy a r) (Ioi a) ∧
    (∫ r in Ioi a, mask R r * radialEnergy a r) = ∫ r in Ioi a, radialEnergy a r := by
  refine preserve (by linarith) q (radialEnergy_integrable ha) ?_ (.inl rfl)
  intro r
  rw [radialEnergy,radialEnergy,mul_zpow]
  norm_num
  ring

theorem high (ha : 0 < a) (q : a ≤ R/2) :
    IntegrableOn (fun r => mask R r * ALE.high a r) (Ioi a) ∧
    (∫ r in Ioi a, mask R r * ALE.high a r) = ∫ r in Ioi a, ALE.high a r := by
  refine preserve (by linarith) q (ALE.high_integrable ha) ?_ (.inr rfl)
  intro r
  rw [ALE.high,ALE.high,mul_zpow]
  norm_num
  ring

end Ricci5.ExactCut
