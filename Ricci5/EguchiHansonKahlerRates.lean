import Ricci5.EguchiHansonRealGram
import Ricci5.KummerClosedRates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The closed Kähler form implies an identity for the derivative
of the real metric on each constant pair of coordinate directions. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

open Ricci5.Kummer.Forms

theorem kahler_local (ha : 0<a) {S : ℝ} (hs : 0<S) {p : C2} (hp : radiusSq p<S)
    (u v : C2) :
    dOne (dc (capPotential a S)) p ![u,v]=((frame a p).pair u v).im := by
  let H := metricFrame a S p
  have h := congrArg Complex.im (H.polarization u v)
  simp [Complex.mul_im] at h
  rw [ddc_polarization (capPotential_smooth ha hs),capPotential_levi ha hs,
    capPotential_levi ha hs,frame_core hs hp]
  change (H.square (u-Complex.I • v)-H.square (u+Complex.I • v))/4=(H.pair u v).im
  linarith only [h]

theorem turn (H : HermitianCoframe) (u w : C2) :
    H.pair (Complex.I • u) w= -Complex.I * H.pair u w := by
  rw [← H.hermitian,H.smul_right,Complex.star_def,map_mul,Complex.conj_I]
  rw [← Complex.star_def,H.hermitian]

theorem rotated_pair (H : HermitianCoframe) (u w : C2) :
    realPair H (Complex.I • u) w=(H.pair u w).im := by
  simp [realPair,turn,Complex.mul_re]

theorem pair_closed (ha : 0<a) (p u w : C2) :
    fderiv ℝ (fun y => realPair (frame a y) u w) p u +
      fderiv ℝ (fun y => realPair (frame a y) (Complex.I • u) w) p (Complex.I • u) =
      fderiv ℝ (fun y => realPair (frame a y) u u) p w := by
  let S := radiusSq p+1
  have hs : 0<S := add_pos_of_nonneg_of_pos (radiusSq_nonneg _) zero_lt_one
  have j : ∀ᶠ y in 𝓝 p, radiusSq y<S := (isOpen_lt radiusSq_continuous continuous_const).mem_nhds
    (show radiusSq p<S from lt_add_one _)
  let α := dc (capPotential a S)
  have e := closed_rates (dc_smooth (capPotential_smooth ha hs)).contDiffAt u (Complex.I • u) w
    (p:=p)
  have a₁ : (fun y => dOne α y ![Complex.I • u,w]) =ᶠ[𝓝 p]
      (fun y => -realPair (frame a y) u w) := by
    filter_upwards [j] with y hy
    unfold α
    rw [kahler_local ha hs hy,turn]
    simp [realPair,Complex.mul_im]
  have a₂ : (fun y => dOne α y ![u,w]) =ᶠ[𝓝 p]
      (fun y => realPair (frame a y) (Complex.I • u) w) := by
    filter_upwards [j] with y hy
    unfold α
    rw [kahler_local ha hs hy,rotated_pair]
  have a₃ : (fun y => dOne α y ![u,Complex.I • u]) =ᶠ[𝓝 p]
      (fun y => realPair (frame a y) u u) := by
    filter_upwards [j] with y hy
    unfold α
    rw [kahler_local ha hs hy,HermitianCoframe.smul_right]
    simp [realPair,Complex.mul_im]
  unfold α at a₁ a₂ a₃
  rw [a₁.fderiv_eq,a₂.fderiv_eq,a₃.fderiv_eq,fderiv_fun_neg,
      ContinuousLinearMap.neg_apply] at e
  linarith only [e]

end Ricci5.Kummer.EHMaximum.RealChart
