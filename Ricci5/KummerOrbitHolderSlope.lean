import Ricci5.KummerOrbitHolderUpgrade

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set Labels} {f : Labels → E} {β L : ℝ} {u : Labels}

def powerSlope (f : Labels → E) (u p : Labels) (n : ℕ) :=
  (2:ℝ)^n • (f (u+(1/2:ℝ)^n • p) - f u)

def powerRatio (β : ℝ) := 2 * (1/2:ℝ)^β

theorem powerRatio_lt (bp : 1 < β) : powerRatio β < 1 := by
  have l := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2 < 1) bp
  rw [Real.rpow_one] at l
  unfold powerRatio;linarith

theorem powerRatio_eq (β L : ℝ) (n : ℕ) {D : ℝ} (dp : 0 ≤ D) :
    (2:ℝ)^n * (L * ((1/2:ℝ)^n * D)^β) = L*D^β * powerRatio β ^ n := by
  rw [Real.mul_rpow (by positivity) dp,←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
    mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),powerRatio,mul_pow]
  ring

theorem half_shift (u p : Labels) (n : ℕ) :
    dist (u+(1/2:ℝ)^n • p) u = (1/2:ℝ)^n * ‖p‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem ParallelPower.slope_step (h : ParallelPower f S β L) (hu : u ∈ S)
    (p : Labels) (n : ℕ) (small : (1/2:ℝ)^n * ‖p‖ ≤ 1)
    (inside : closedBall u ((1/2:ℝ)^n * ‖p‖) ⊆ S) :
    dist (powerSlope f u p n) (powerSlope f u p (n+1)) ≤
      L*‖p‖^β * powerRatio β ^ n := by
  by_cases z : p = 0
  · subst p
    simp only [powerSlope,smul_zero,add_zero,sub_self,dist_self]
    by_cases bz : β = 0
    · subst β
      have e := h 1 ⟨one_pos,le_rfl⟩ u hu u hu (by simp) u hu (by simp)
        u hu (by simp) u hu (by simp) rfl
      have lp : 0 ≤ L := by simpa using e
      unfold powerRatio;positivity
    · simp [Real.zero_rpow bz]
  let v := u+(1/2:ℝ)^(n+1) • p
  let w := u+(1/2:ℝ)^n • p
  let r := (1/2:ℝ)^n * ‖p‖
  have rp : 0 < r := by unfold r;positivity
  have a : dist v u ≤ r := by
    unfold v r
    rw [half_shift,pow_succ]
    nlinarith only [rp,show 0 ≤ (1/2:ℝ)^n * ‖p‖ by positivity]
  have b : dist w u ≤ r := (half_shift _ _ _).le
  have eq : w-v = v-u := by
    unfold w v
    rw [pow_succ]
    module
  have m := h r ⟨rp,small⟩ u hu v (inside a) a w (inside b) b u hu
    (by rw [dist_self];exact rp.le) v (inside a) a eq
  rw [dist_eq_norm,←powerRatio_eq β L n (norm_nonneg p)]
  have t : powerSlope f u p n - powerSlope f u p (n+1) =
      (2:ℝ)^n • ((f w-f v)-(f v-f u)) := by
    change (2:ℝ)^n • (f w-f u) - (2:ℝ)^(n+1) • (f v-f u) = _
    rw [pow_succ,mul_smul,two_smul]
    module
  rw [t,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left m (by positivity)


def powerLimit (f : Labels → E) (u p : Labels) := limUnder atTop (powerSlope f u p)

theorem shrinking_radius (D : ℝ) :
    Tendsto (fun n : ℕ => (1/2:ℝ)^n * D) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_const D

variable [CompleteSpace E]

theorem ParallelPower.slope_limit (h : ParallelPower f S β L) (bp : 1 < β)
    (hu : S ∈ 𝓝 u) (p : Labels) :
    Tendsto (powerSlope f u p) atTop (𝓝 (powerLimit f u p)) := by
  obtain ⟨R,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((shrinking_radius ‖p‖).eventually
    (gt_mem_nhds (lt_min rp one_pos)))
  have c : CauchySeq (powerSlope f u p) := by
    apply (cauchySeq_shift N).mp
    apply cauchySeq_of_le_geometric (powerRatio β) (L*‖p‖^β * powerRatio β ^ N) (powerRatio_lt bp)
    intro n
    obtain ⟨a,b⟩ := lt_min_iff.mp (hN (n+N) (Nat.le_add_left _ _))
    rw [show n+1+N=n+N+1 by omega, mul_assoc,←pow_add,add_comm N]
    exact h.slope_step (mem_of_mem_nhds hu) p _ b.le ((closedBall_subset_closedBall a.le).trans sub)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete c)

theorem ParallelPower.expansion (h : ParallelPower f S β L) (bp : 1 < β)
    (hu : S ∈ 𝓝 u) {p : Labels} (sm : ‖p‖ ≤ 1) (inside : closedBall u ‖p‖ ⊆ S) :
    ‖f (u+p)-f u-powerLimit f u p‖ ≤ L/(1-powerRatio β) * ‖p‖^β := by
  have le (n : ℕ) : (1/2:ℝ)^n * ‖p‖ ≤ ‖p‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have e := dist_le_of_le_geometric_of_tendsto₀ (powerRatio β) (L*‖p‖^β) (powerRatio_lt bp)
    (fun n => h.slope_step (mem_of_mem_nhds hu) p n ((le n).trans sm)
      ((closedBall_subset_closedBall (le n)).trans inside)) (h.slope_limit bp hu p)
  simpa only [dist_eq_norm,powerSlope,pow_zero,one_smul,div_mul_eq_mul_div] using e


theorem ParallelPower.limit_add (h : ParallelPower f S β L) (bp : 1 < β)
    (hu : S ∈ 𝓝 u) (p q : Labels) :
    powerLimit f u (p+q) = powerLimit f u p + powerLimit f u q := by
  let D := ‖p‖+‖q‖+1
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨R,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  have lim := ((h.slope_limit bp hu (p+q)).sub
    ((h.slope_limit bp hu p).add (h.slope_limit bp hu q))).norm
  have zero : Tendsto (fun n : ℕ => L*D^β * powerRatio β ^ n) atTop (𝓝 0) := by
    have nn : 0 ≤ powerRatio β := by unfold powerRatio;positivity
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nn (powerRatio_lt bp)).const_mul (L*D^β)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto lim zero
  filter_upwards [(shrinking_radius D).eventually (gt_mem_nhds (lt_min rp one_pos))] with n hn
  obtain ⟨a,b⟩ := lt_min_iff.mp hn
  let v := fun z : Labels => u+(1/2:ℝ)^n • z
  let r := (1/2:ℝ)^n * D
  have pos : 0 < r := by unfold r;positivity
  have m (z : Labels) (hz : ‖z‖ ≤ D) : dist (v z) u ≤ r := by
    rw [show v z = _ from rfl,half_shift]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have w := m p (by unfold D; linarith [norm_nonneg q])
  have t := m q (by unfold D; linarith [norm_nonneg p])
  have z := m (p+q) ((norm_add_le p q).trans (le_add_of_nonneg_right zero_le_one))
  have i : closedBall u r ⊆ S := (closedBall_subset_closedBall a.le).trans sub
  have e := h r ⟨pos,b.le⟩ u (mem_of_mem_nhds hu) (v p) (i w) w (v (p+q)) (i z) z
    u (mem_of_mem_nhds hu) (by rw [dist_self];exact pos.le) (v q) (i t) t
    (by unfold v;rw [smul_add];abel)
  have l : powerSlope f u (p+q) n - (powerSlope f u p n + powerSlope f u q n) =
      (2:ℝ)^n • ((f (v (p+q))-f (v p))-(f (v q)-f u)) := by
    unfold powerSlope v
    rw [←smul_add,←smul_sub]
    congr 1
    abel
  rw [l,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← powerRatio_eq β L n dp.le]
  exact mul_le_mul_of_nonneg_left e (by positivity)

end Ricci5.Kummer.Forms.IndependentMarking
