import Ricci5.KummerExactCutBlend

/-! # Exact projected density with finite radial support -/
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

open ALE (Spin signedMass density)
variable {dz dt V₀ : ℝ} {uz ut dv v₀ : Spin}

theorem signed (ha : 0 < a) (q : a ≤ R/2) :
    IntegrableOn (fun r => mask R r * signedMass a r) (Ioi a) ∧
    (∫ r in Ioi a, mask R r * signedMass a r) = ∫ r in Ioi a, signedMass a r := by
  obtain ⟨m,g⟩ := energy ha q
  obtain ⟨n,h⟩ := high ha q
  simp only [ALE.split_mass,mul_sub]
  exact ⟨m.sub n,by rw [integral_sub m n,g,h,
    integral_sub (radialEnergy_integrable ha) (ALE.high_integrable ha)]⟩

theorem preserve_density (ha : 0 < a) (q : a ≤ R/2) :
    (∫ r in Ioi a, mask R r * density a dz dt V₀ uz ut dv v₀ r) =
      ∫ r in Ioi a, density a dz dt V₀ uz ut dv v₀ r := by
  let F := v₀ ⬝ᵥ ALE.forcing (a^2) dz dt V₀ uz ut dv
  let W := dz/a^2 * (v₀ ⬝ᵥ ALE.velocity (a^2) dz uz)
  obtain ⟨m,g⟩ := energy ha q
  obtain ⟨n,h⟩ := signed ha q
  have e : (fun r => mask R r * density a dz dt V₀ uz ut dv v₀ r) =ᵐ[volume.restrict (Ioi a)]
      fun r => mask R r * radialEnergy a r * F - mask R r * signedMass a r * W := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y k
    rw [ALE.density_eq ha k,mul_sub,← mul_assoc,← mul_assoc]
  rw [integral_congr_ae e,integral_sub (m.mul_const _) (n.mul_const _),
    integral_mul_const,integral_mul_const,g,h,ALE.signed_zero ha,
    radialEnergy_tail a ha,div_self ha.ne',one_pow,mul_one,zero_mul,sub_zero,ALE.density_total ha]

end Ricci5.ExactCut
