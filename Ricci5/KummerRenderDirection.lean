import Ricci5.KummerBalanceEquation
import Ricci5.KummerB4Classical

/-! # Directional derivatives for continuous linear maps and spatial slices -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

omit [FiniteDimensional ℝ V] in
theorem lift (a : Frame V Ix) {L : ℝ → Lin V W} {D : Lin V W} {t : ℝ}
    (h : ∀ x : V, HasDerivAt (fun s => L s x) (D x) t) : HasDerivAt L D t := by
  let S := ContinuousLinearMap.smulRightL ℝ V W
  have r (l : Lin V W) : (∑ i, S (a.l i) (l (a.e i))) = l := by
    apply ContinuousLinearMap.ext; intro v
    conv_rhs => rw [←a.expand v]
    simp only [sum_apply,map_sum,map_smul]
    rfl
  have e := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (S (a.l i)).hasFDerivAt.comp_hasDerivAt t (h (a.e i)))
  simpa only [Function.comp_apply,r] using e

@[simp] theorem slide_zero (i : Ix) (z : Y) : slide i 0 z = z := by simp [slide]

theorem tends (i : Ix) (z : Y) : Tendsto (fun t => slide i t z) (𝓝 0) (𝓝 z) :=
  by
    have h : Continuous (fun t => slide i t z) := by unfold slide; fun_prop
    simpa only [slide_zero] using h.tendsto 0

theorem spatial_rate {F : Field} (s : DifferentiableAt ℝ (AtlasHeat.slice F z.1) z.2) (i : Ix) :
    HasDerivAt (fun t => F (slide i t z)) (ds i F z) 0 := line s _

end Ricci5.Render
