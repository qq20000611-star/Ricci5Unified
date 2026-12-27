import Ricci5.ChartDifferenceQuotient
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Quantitative uniform convergence of the dyadic differences of a
Hessian when its normalized first differences have a common spatial
Hölder bound. The limit retains the same exponent and seminorm. -/
noncomputable section
open Set Function Filter Metric Topology
namespace Ricci5.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def halfStep (v : E) (n : ℕ) := ((1/2:ℝ)^n) • v
def dyadicQuot (f : E → F) (v : E) (n : ℕ) (x : E) := ((2:ℝ)^n) • (f (x+halfStep v n)-f x)

theorem dyadic_split (f : E → F) (v x : E) (n : ℕ) :
    dyadicQuot f v n x=(1/2:ℝ) • (dyadicQuot f v (n+1) (x+halfStep v (n+1))+dyadicQuot f v (n+1) x) := by
  have half : halfStep v (n+1)+halfStep v (n+1)=halfStep v n := by
    unfold halfStep; rw [←add_smul,pow_succ]; congr 1; ring
  unfold dyadicQuot
  rw [add_assoc,half,←smul_add,sub_add_sub_cancel,smul_smul,pow_succ]
  congr 1; ring

theorem dyadic_spatial_limit [CompleteSpace F] (f : E → F) (v : E)
    {U K : Set E} (inside : K⊆U) (buffer : ∀ x∈K, ∀ n, x+halfStep v (n+1)∈U)
    {α C : ℝ} (ha : 0<α) (hC : 0≤C)
    (hold : ∀ n, ∀ x∈U, ∀ y∈U, dist (dyadicQuot f v n x) (dyadicQuot f v n y)≤C*dist x y^α) :
    ∃ g : E → F, TendstoUniformlyOn (dyadicQuot f v) g atTop K ∧
      ∀ x∈K, ∀ y∈K, dist (g x) (g y)≤C*dist x y^α := by
  let q : ℝ := (1/2:ℝ)^α
  have qpos : 0≤q := Real.rpow_nonneg (by norm_num) _
  have qlt : q<1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let D := C*‖v‖^α
  have Dpos : 0≤D := mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have step (x : E) (hx : x∈K) (n : ℕ) :
      dist (dyadicQuot f v n x) (dyadicQuot f v (n+1) x) ≤ D*q^n := by
    let y := x+halfStep v (n+1)
    have est := hold (n+1) y (buffer x hx n) x (inside hx)
    have he : dist y x=((1/2:ℝ)^(n+1))*‖v‖ := by
      simp [y,dist_eq_norm,halfStep,norm_smul,Real.norm_eq_abs]
    rw [he,Real.mul_rpow (by positivity) (norm_nonneg _),←Real.rpow_natCast_mul (by norm_num : 0≤(1/2:ℝ))] at est
    have hp : (1/2:ℝ)^(((n+1:ℕ):ℝ)*α)=q^(n+1) := by
      rw [mul_comm,Real.rpow_mul (by norm_num : 0≤(1/2:ℝ)),Real.rpow_natCast]
    rw [hp] at est
    have ee : dyadicQuot f v n x-dyadicQuot f v (n+1) x=
        (1/2:ℝ) • (dyadicQuot f v (n+1) y-dyadicQuot f v (n+1) x) := by
      rw [dyadic_split f v x n]; dsimp only [y]; module
    rw [dist_eq_norm,ee,norm_smul,←dist_eq_norm]
    rw [Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(1/2:ℝ))]
    have dec : D*q^(n+1)≤D*q^n := by rw [pow_succ,←mul_assoc]; exact mul_le_of_le_one_right (by positivity) qlt.le
    calc
      _ ≤ dist (dyadicQuot f v (n+1) y) (dyadicQuot f v (n+1) x) :=
        mul_le_of_le_one_left dist_nonneg (by norm_num)
      _ ≤ D*q^(n+1) := est.trans_eq (by dsimp [D]; ring)
      _ ≤ _ := dec
  have lim (x : K) := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q D qlt (step x x.property))
  choose l hl using lim
  classical
  let g (x : E) := if h : x∈K then l ⟨x,h⟩ else 0
  have limg (x : E) (hx : x∈K) : Tendsto (fun n => dyadicQuot f v n x) atTop (𝓝 (g x)) := by simpa [g,hx] using hl ⟨x,hx⟩
  refine ⟨g,?_,fun x hx y hy => le_of_tendsto ((limg x hx).dist (limg y hy)) (Eventually.of_forall fun n => hold n x (inside hx) y (inside hy))⟩
  rw [Metric.tendstoUniformlyOn_iff]
  have small : Tendsto (fun n : ℕ => D*q^n/(1-q)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=D)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one qpos qlt) |>.div_const (1-q)
  intro ε hε
  filter_upwards [small.eventually_lt_const hε] with n hn x hx
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto q D qlt (step x hx) (limg x hx) n).trans_lt hn

end Ricci5.Analysis
