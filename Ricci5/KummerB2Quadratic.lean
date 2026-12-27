import Ricci5.KummerB2Region

/-! # Recovering derivatives from the scaled Taylor remainders -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g h : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

def lin (c : Fin m → ℝ) : Param m →L[ℝ] ℝ :=
  ∑ i, c i • ContinuousLinearMap.proj i

theorem lin_apply (c : Fin m → ℝ) (v : Param m) :
    lin c v = ∑ i, v i * c i := by
  simp [lin,mul_comm]

theorem lin_unit (c : Fin m → ℝ) (i : Fin m) : lin c (Pi.single i 1) = c i := by
  simp [lin_apply,Pi.single_apply]

theorem quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {p : E} {C : ℝ}
    (h : ∀ᶠ q in 𝓝 p, |f q - f p - L (q-p)| ≤ C * ‖q-p‖^2) :
    HasFDerivAt f L p := by
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have z : Tendsto (fun q => C*‖q-p‖) (𝓝 p) (𝓝 0) := by
    have t : Tendsto (fun q => q) (𝓝 p) (𝓝 p) := tendsto_id
    simpa using (t.sub_const p).norm.const_mul C
  filter_upwards [h,z.eventually (gt_mem_nhds hc)] with q hq hq'
  rw [Real.norm_eq_abs]
  exact hq.trans (by rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right hq'.le (norm_nonneg _))

theorem unscale {y d C : ℝ} (a : d = 0 → y = 0)
    (b : |(d⁻¹)^2*y| ≤ C) : |y| ≤ C*d^2 := by
  by_cases z : d = 0
  · simp [a z,z]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow,← div_eq_inv_mul] at b
  exact (div_le_iff₀ (sq_pos_of_ne_zero z)).mp b

theorem enlarge_ball {x : X} (hx : x ∈ ball (0:X) R) :
    ∃ r ∈ Ioo (0:ℝ) R, x ∈ closedBall (0:X) r := by
  obtain ⟨r,h,k⟩ := exists_between (mem_ball.mp hx)
  exact ⟨r,⟨dist_nonneg.trans_lt h,k⟩,mem_closedBall.mpr h.le⟩

theorem Second.has (h : Second U R f F) (w) {p} (hp : p ∈ U.dom w) (j) {x}
    (hx : x ∈ ball (0:X) R) :
    HasFDerivAt (fun q => f w q j x) (lin (fun i => F i w p j x)) p := by
  obtain ⟨r,hr,xx⟩ := enlarge_ball hx
  obtain ⟨C,_,k⟩ := Uniform.val h _ hr
  apply quadratic (C:=C)
  filter_upwards [(U.opens w).mem_nhds hp] with q hq
  apply unscale
  · intro z
    rw [sub_eq_zero.mp (norm_eq_zero.mp z)]
    simp
  rw [lin_apply]
  exact k (⟨w,p,q,hp,hq⟩,j) x xx

theorem Second.identify (h : Second U R f F) (i) : OnRegion U R (da f i) (F i) := by
  rintro ⟨a,j⟩ x hx
  change D (fun q => f a.w q j x) i a.p = _
  rw [partialDeriv,(h.has _ a.mem _ hx).fderiv,lin_unit]
  rfl

end Ricci5.Kummer.AxialGauge
