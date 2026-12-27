import Ricci5.KummerALEArea

/-! # Angular velocity on the Euler chart and its radial derivative -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

def rates (b : ℝ) (u : Spin) (y : Space4) : Spin :=
  ![turn b (y 0)*u 0,turn b (y 0)*u 1,u 2]

def beta (b : ℝ) (u : Spin) (y : Space4) : Space4 :=
  let c := Real.cos (y 3)
  let s := Real.sin (y 3)
  let q := rates b u y
  let k := (s*q 0+c*q 1)/Real.sin (y 1)
  ![0,c*q 0-s*q 1,k,q 2-Real.cos (y 1)*k]

theorem beta_zero (b : ℝ) (u : Spin) (y : Space4) : beta b u y 0 = 0 := rfl

theorem beta_smooth (h : 0 < b) (y : x ∈ chart 0) (u : Spin) :
    ContDiffAt ℝ ∞ (beta b u) x := by
  have e := (Real.sin_pos_of_mem_Ioo y.2).ne'
  unfold beta
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [rates,turn,rad_sq] <;> fun_prop (disch := first | assumption | positivity)

theorem beta_link (y : x ∈ chart 0) (b : ℝ) (u : Spin) (i : Fin 3) :
    ∑ j, beta b u x j * link x i j = rates b u x i := by
  have e := (Real.sin_pos_of_mem_Ioo y.2).ne'
  have a : Real.cos (x 3)^2 = 1 - Real.sin (x 3)^2 := by
    linarith [Real.sin_sq_add_cos_sq (x 3)]
  fin_cases i <;> simp [Fin.sum_univ_four,beta,link,dx] <;> field_simp <;> ring_nf <;>
    simp only [a] <;> ring

def slope (b w : ℝ) := b^2/(rad b w)^6

theorem turn_deriv (h : 0 < b) (w : ℝ) :
    HasDerivAt (turn b) (slope b w) w := by
  have p : w^2 + b^2 ≠ 0 := by positivity
  have r := rad_pos h w
  have m := (((hasDerivAt_id' w).pow 2).add_const (b^2)).sqrt p
  have q : HasDerivAt (fun x => (rad b x)^2) (w/(rad b w)^2) w := by
    simp_rw [rad_sq]
    apply m.congr_deriv
    simp [Pi.pow_apply]
    ring
  apply ((hasDerivAt_id' w).div q (by positivity)).congr_deriv
  unfold slope
  field_simp
  linarith [rad_four b w]

end Ricci5.ALE
