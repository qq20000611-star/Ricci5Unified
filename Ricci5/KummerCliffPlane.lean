import Ricci5.KummerCliffEven

/-! # The horizontal sectional curvature at a rescaled bolt -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric AdaptedGeometry
open scoped Matrix
variable {T : ℝ} {A G : ℝ → MetricField} {a : ℝ → ℝ}

open Intrinsic
def weights (r : ℝ) : Space4 := ![1,1,r^2,r^2]
def restrict (r : ℝ) (g : MetricField) (p : Space4) : Mat4 :=
  (r^2)⁻¹ • axisPull 0 (weights r) (induced g 0) p

variable {g h : MetricField} {P : Space4 → Mat4} {F : Space5 → Space5} {r : ℝ}

theorem section_germ {A B : Space4 → Mat4} (e : A =ᶠ[𝓝 0] B) :
    coordinateSectional A 0 0 1 = coordinateSectional B 0 0 1 := by
  simp only [coordinateSectional,ShiftedSlice.riemann_germ e,e.eq_of_nhds]

theorem rescale (d : RegularAt h 0) (k : 0 < r) :
    coordinateSectional (restrict r h) 0 0 1 = r^2 * coordinateSectional (induced h 0) 0 0 1 := by
  have t : axisMap 0 (weights r) 0 = 0 := funext fun _ => by simp [axisMap]
  have m : RegularAt (induced h 0) (axisMap 0 (weights r) 0) := by
    rw [t]
    exact RegularAt.induced (by rwa [insert_zero])
  have l (i : Fin 4) : weights r i ≠ 0 := by fin_cases i <;> simp [weights,k.ne']
  rw [show restrict r h = fun y => (r^2)⁻¹ • axisPull 0 (weights r) (induced h 0) y from rfl,
    sectional_scale _ (inv_ne_zero (pow_ne_zero _ k.ne')),sectional_axisPull m l,t,
    div_inv_eq_mul,mul_comm]

theorem control (l : Low g h F 0) (k : 0 < r) (v : Mirror g)
    (t : Tangential g 0 0) :
    |coordinateSectional (restrict r g) 0 0 1| ≤ r^2 * riemannNorm h (F 0) := by
  obtain ⟨G,f,j,c,m⟩ := l.located t
  have u : Tendsto (axisMap 0 (weights r)) (𝓝 0) (𝓝 0) := by
    have w : axisMap 0 (weights r) 0 = 0 := funext fun _ => by simp [axisMap]
    simpa only [w] using (axisMap_smooth 0 (weights r)).continuous.tendsto 0
  have e : restrict r g =ᶠ[𝓝 0] restrict r G := by
    filter_upwards [u.eventually (show induced g 0 =ᶠ[𝓝 0] induced G 0 from j.induced)] with x q
    simp only [restrict,axisPull,q]
  have a := sampled_gauss j.regular (by norm_num : (0:ℝ) < 1)
  rw [sample_intrinsic j.regular (by norm_num : (0:ℝ) < 1),← j.second,v.flat l] at a
  simp only [zero_mul,add_zero,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at a
  have b : coordinateSectional (induced G 0) 0 0 1 = ambientPlane G 0 := a
  rw [section_germ e,rescale j.regular k,b,abs_mul,abs_of_nonneg (sq_nonneg r),←m,←c.riemannNorm]
  exact mul_le_mul_of_nonneg_left (sampled_norm j.regular) (sq_nonneg _)

end Ricci5.Cliff
