import Ricci5.KummerALEForms
import Ricci5.EguchiHansonFrameDirections

/-! # The fixed material chart is exactly the Eguchi–Hanson Euler chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.AngularForms.FrameJet

def fromEuler (a : ℝ) (y : Space4) : Space4 :=
  ![discRoot a (y 0),y 1,y 2,y 3]
def toEuler (b : ℝ) (y : Space4) : Space4 := ![rad b (y 0),y 1,y 2,y 3]

theorem from_mem (ha : 0 < a) (p : x ∈ chart a) : fromEuler a x ∈ chart 0 :=
  ⟨disc_pos ha p.1,p.2⟩

theorem to_mem (ha : 0 < a) (p : x ∈ chart 0) : toEuler (a^2) x ∈ chart a :=
  ⟨rad_gt ha p.1,p.2⟩

theorem to_from_rad (ha : 0 < a) (e : a < r) : rad (a^2) (discRoot a r) = r := by
  have p := ha.trans e
  have d := sub_pos.mpr (pow_lt_pow_left₀ e ha.le (by decide : 4 ≠ 0))
  rw [rad,discRoot,Real.sq_sqrt d.le,← pow_mul,show (2:ℕ)*2 = 4 by decide,sub_add_cancel,
    show (4:ℕ)=2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq p.le]

theorem from_to_rad (a : ℝ) (e : 0 ≤ w) : discRoot a (rad (a^2) w) = w := by
  rw [discRoot,rad_four,← pow_mul,show (2:ℕ)*2 = 4 by decide,add_sub_cancel_right,
    Real.sqrt_sq e]

theorem to_from (ha : 0 < a) (p : x ∈ chart a) : toEuler (a^2) (fromEuler a x) = x := by
  ext i
  fin_cases i <;> simp [toEuler,fromEuler,to_from_rad ha p.1]

theorem from_to (a : ℝ) (p : x ∈ chart 0) : fromEuler a (toEuler (a^2) x) = x := by
  have e : 0 < x 0 := p.1
  ext i
  fin_cases i <;> simp [toEuler,fromEuler,from_to_rad a e.le]

def eulerJac (a : ℝ) (y : Space4) : Mat4 :=
  diagonal ![2*(y 0)^3/discRoot a (y 0),1,1,1]

theorem coframe_change (ha : 0 < a) (p : x ∈ chart a) :
    E (a^2) (fromEuler a x) * eulerJac a x = co a x := by
  have q := ha.trans p.1
  have s := disc_pos ha p.1
  ext i j
  rw [eulerJac,Matrix.mul_diagonal,E_entry]
  cases i using Fin.cases with
  | zero =>
    change weight _ _ 0 * dx 0 j * _ = radialLength _ _ * dx 0 j
    fin_cases j <;> simp [weight,fromEuler,radialLength,dx,to_from_rad ha p.1]
    field_simp
  | succ i =>
    change weight _ _ i.succ * link (fromEuler a x) i j * _ = angularLength _ _ i * link x i j
    fin_cases i <;> fin_cases j <;>
      simp [weight,fromEuler,angularLength,link,dx,to_from_rad ha p.1]

theorem E_invert (h : 0 < b) (p : x ∈ chart 0) : IsUnit (E b x).det := by
  let a := Real.sqrt b
  have k : 0 < a := Real.sqrt_pos.mpr h
  have g := invert k (to_mem k p)
  rw [←coframe_change k (to_mem k p),from_to a p,Matrix.det_mul,
    show a^2=b from Real.sq_sqrt h.le] at g
  exact isUnit_of_mul_isUnit_left g

end Ricci5.ALE
