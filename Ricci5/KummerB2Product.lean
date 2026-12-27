import Ricci5.KummerB2Raw

/-! # A product-space derivative from a uniform parameter remainder -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

def pairLin (P : Param m →L[ℝ] ℝ) (L : X →L[ℝ] ℝ) : Param m × X →L[ℝ] ℝ :=
  P.comp (ContinuousLinearMap.fst ℝ _ _) + L.comp (ContinuousLinearMap.snd ℝ _ _)

theorem has_product {v : Param m → X → ℝ} {P : X → Param m →L[ℝ] ℝ}
    {L : X →L[ℝ] ℝ} {p : Param m} {x : X}
    (d : HasFDerivAt (v p) L x) (s : ContinuousAt P x) {C : ℝ}
    (r : ∀ᶠ t : Param m × X in 𝓝 (p,x),
      |v t.1 t.2 - v p t.2 - P t.2 (t.1-p)| ≤ C*‖t.1-p‖^2) :
    HasFDerivAt (fun t : Param m × X => v t.1 t.2) (pairLin (P x) L) (p,x) := by
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have c₃ : 0 < c/3 := by positivity
  have f : Tendsto (fun t : Param m × X => C*‖t.1-p‖) (𝓝 (p,x)) (𝓝 0) := by
    simpa using ((continuous_fst.tendsto (p,x)).sub_const p).norm.const_mul C
  have g : Tendsto (fun y => ‖P y-P x‖) (𝓝 x) (𝓝 0) := by
    simpa using (s.tendsto.sub_const (P x)).norm
  have a : Tendsto Prod.snd (𝓝 (p,x)) (𝓝 x) := continuous_snd.tendsto _
  filter_upwards [r,f.eventually (gt_mem_nhds c₃),a.eventually
    (g.eventually (gt_mem_nhds c₃)),a.eventually (Asymptotics.isLittleO_iff.mp
      (hasFDerivAt_iff_isLittleO.mp d) c₃)] with t h e k j
  have p₁ : ‖t.1-p‖ ≤ ‖t-(p,x)‖ := le_max_left _ _
  have p₂ : ‖t.2-x‖ ≤ ‖t-(p,x)‖ := le_max_right _ _
  have h₁ : |v t.1 t.2-v p t.2-P t.2 (t.1-p)| ≤ c/3*‖t-(p,x)‖ := by
    rw [sq,← mul_assoc] at h
    exact h.trans (mul_le_mul e.le p₁ (norm_nonneg _) c₃.le)
  have h₂ : |v p t.2-v p x-L (t.2-x)| ≤ c/3*‖t-(p,x)‖ := by
    rw [← Real.norm_eq_abs]
    exact j.trans (mul_le_mul_of_nonneg_left p₂ c₃.le)
  have h₃ : |P t.2 (t.1-p)-P x (t.1-p)| ≤ c/3*‖t-(p,x)‖ := by
    rw [← Real.norm_eq_abs]
    exact ((P t.2-P x).le_opNorm _).trans (mul_le_mul k.le p₁ (norm_nonneg _) c₃.le)
  rw [Real.norm_eq_abs]
  change |v t.1 t.2-v p x-(P x (t.1-p)+L (t.2-x))| ≤ _
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem lin_contDiff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Fin d → E → ℝ} {x : E} {b : WithTop ℕ∞}
    (h : ∀ i, ContDiffAt ℝ b (u i) x) : ContDiffAt ℝ b (fun y => lin (fun i => u i y)) x :=
  ContDiffAt.sum (fun i _ => (h i).smul contDiffAt_const)

theorem spatial_derivative (v : X → ℝ) (x : X) :
    fderiv ℝ v x = lin (fun i => D v i x) := by
  ext y
  rw [lin_apply,expansion]
  simp only [smul_eq_mul,partialDeriv]

theorem Good.joint_deriv (h : Good U R (n+1) f) (w) (j) (z : Param m × X)
    (a : z ∈ U.dom w ×ˢ ball (0:X) R) :
    HasFDerivAt (fun t : Param m × X => f w t.1 j t.2)
      (pairLin (lin (fun i => da f i w z.1 j z.2)) (lin (fun k => dx f k w z.1 j z.2))) z := by
  obtain ⟨r,hr,hx⟩ := exists_between (mem_ball.mp a.2)
  have r₀ : 0 < r := dist_nonneg.trans_lt hr
  obtain ⟨C,_,b⟩ := Uniform.val h.second r ⟨r₀,hx⟩
  have d := (h.values.smooth w a.1 j a.2).differentiableAt (by simp)
  have e := d.hasFDerivAt
  rw [spatial_derivative] at e
  refine has_product (v:=fun p x => f w p j x) (P:=fun x => lin (fun i => da f i w z.1 j x))
    e (lin_contDiff (u:=fun i x => da f i w z.1 j x)
      (fun i => (h.derivative i).values.smooth w a.1 j a.2)).continuousAt (C:=C) ?_
  filter_upwards [((U.opens w).prod isOpen_ball).mem_nhds
    (show z ∈ U.dom w ×ˢ ball (0:X) r from ⟨a.1,mem_ball.mpr hr⟩)] with t ht
  apply unscale
  · intro e
    rw [sub_eq_zero.mp (norm_eq_zero.mp e)]
    simp
  rw [lin_apply]
  exact b (⟨w,z.1,t.1,a.1,ht.1⟩,j) t.2 (ball_subset_closedBall ht.2)

end Ricci5.Kummer.AxialGauge
