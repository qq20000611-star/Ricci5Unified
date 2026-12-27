import Ricci5.KummerCapacityCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth test functions and cutoffs supported in shrinking balls of the covering
four-torus, with one constant for all radii and all centres. -/
noncomputable section
open Set Filter Metric Topology
namespace Ricci5.Kummer.FlatHodge
open Hopf

structure Test where
  val : C(Torus,ℂ)
  grad : Fin 4 → C(Torus,ℂ)
  smooth : ContDiff ℝ (⊤ : ℕ∞) (fun v : Source => val (wrap v))
  axis : ∀ (i : Fin 4) (x : Torus), HasDerivAt (fun t : ℝ => val (x+wrap (t • (Pi.single i 1 : Source)))) (grad i x) 0

/-- Multiplying by 1-ψ makes a test vanish wherever ψ is locally one. -/
def Test.cutAway (φ ψ : Test) : Test where
  val := (1-ψ.val)*φ.val
  grad i := (1-ψ.val)*φ.grad i-ψ.grad i*φ.val
  smooth := (contDiff_const.sub ψ.smooth).mul φ.smooth
  axis i x := by
    have h := ((hasDerivAt_const (0:ℝ) (1:ℂ)).sub (ψ.axis i x)).mul (φ.axis i x)
    convert h using 1 <;> simp [Pi.mul_def,Pi.sub_def,add_comm,mul_comm] <;> first | (funext t; ring) | ring

private def unitBump : ContDiffBump (0 : Source) := ⟨1,2,by norm_num,by norm_num⟩
private def model (v : Source) : ℂ := (unitBump v : ℝ)
private theorem model_smooth : ContDiff ℝ (⊤ : ℕ∞) model :=
  Complex.ofRealCLM.contDiff.comp unitBump.contDiff

private theorem model_zero {v : Source} (hv : 2<‖v‖) : model v=0 := by
  have h : unitBump v=0 := unitBump.zero_of_le_dist (by simpa [unitBump] using hv.le)
  simp [model,h]

private theorem model_derivative_zero {v : Source} (hv : 2<‖v‖) : fderiv ℝ model v=0 := by
  have h : model =ᶠ[𝓝 v] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with x hx
    exact model_zero hx
  simpa using h.fderiv_eq

private theorem model_derivative_bound : ∃ K : ℝ, 0≤K ∧ ∀ v, ‖fderiv ℝ model v‖≤K := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Source) 2).exists_bound_of_continuousOn
    (model_smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun v => ?_⟩
  by_cases hv : 2<‖v‖
  · rw [model_derivative_zero hv,norm_zero]; exact le_max_right _ _
  · exact (hC v (by simpa using le_of_not_gt hv)).trans (le_max_left _ _)

private def scaled (r : ℝ) (v : Source) : ℂ := model (r⁻¹ • v)

private theorem scaled_smooth (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaled r) :=
  model_smooth.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun v : Source => r⁻¹ • v) by fun_prop)

private theorem scaled_partial (r : ℝ) (i : Fin 4) (v : Source) :
    flatPartial (scaled r) i v=r⁻¹ • (fderiv ℝ model (r⁻¹ • v) (toBasis (Pi.single i 1))) := by
  let L : Source →L[ℝ] Source := r⁻¹ • ContinuousLinearMap.id ℝ Source
  have h := ((model_smooth.differentiable (by norm_num) (L v)).hasFDerivAt.comp v L.hasFDerivAt).fderiv
  change fderiv ℝ (model ∘ L) v (toBasis (Pi.single i 1))=_
  rw [h,ContinuousLinearMap.comp_apply]
  simp [L]

private theorem scaled_norm {r : ℝ} (hr : 0<r) (v : Source) : ‖r⁻¹ • v‖=‖v‖/r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]

/-- Every positive sufficiently small radius admits a smooth test which is one on
the inner ball, with value and all first derivatives zero off the outer closed ball. -/
theorem shrinking_cutoffs : ∃ K : ℝ, 0≤K ∧ ∀ (p : Torus) {r : ℝ}, 0<r → 2*r<1/4 →
    ∃ ψ : Test,
      (∀ x, ‖x-p‖<r → ψ.val x=1) ∧ (∀ x, ‖ψ.val x‖≤1) ∧
      (∀ i x, ‖ψ.grad i x‖≤K/r) ∧
      (∀ x, 2*r<‖x-p‖ → ψ.val x=0 ∧ ∀ i, ψ.grad i x=0) := by
  obtain ⟨K,hK,H⟩ := model_derivative_bound
  refine ⟨K*shapeBound,mul_nonneg hK shape_pos.le,fun p {r} hr hs => ?_⟩
  have hfar {v : Source} (h : 2*r<‖v‖) : 2<‖r⁻¹ • v‖ := by
    rw [scaled_norm hr,lt_div_iff₀ hr]; exact h
  have ho : ∀ v, 2*r<‖v‖ → scaled r v=0 := fun _ h => model_zero (hfar h)
  have hd (i : Fin 4) (v : Source) (h : 2*r<‖v‖) : flatPartial (scaled r) i v=0 := by
    rw [scaled_partial,model_derivative_zero (hfar h)]
    simp
  have hc (i : Fin 4) : Continuous (flatPartial (scaled r) i) :=
    ((scaled_smooth r).continuous_fderiv (by simp)).clm_apply continuous_const
  let ψ : Test :=
    { val := ⟨chartProfile p (scaled r),chartProfile_continuous (scaled_smooth r).continuous hs ho⟩
      grad i := ⟨chartProfile p (flatPartial (scaled r) i),chartProfile_continuous (hc i) hs (hd i)⟩
      smooth := chartProfile_smooth hs (scaled_smooth r) ho
      axis := fun i _ => chartProfile_axis (scaled_smooth r) hs ho hd i }
  refine ⟨ψ,?_,?_,?_,fun x hx => ⟨chartProfile_zero ho hx,fun i => chartProfile_zero (hd i) hx⟩⟩
  · intro x hx
    have hin : ‖x-p‖<1/4 := by linarith
    have hdist : r⁻¹ • latticeLift (x-p)∈closedBall (0 : Source) 1 := by
      rw [mem_closedBall,dist_zero_right,scaled_norm hr,div_le_one hr]
      exact (norm_latticeLift_le _).trans hx.le
    change chartProfile p (scaled r) x=1
    simp only [chartProfile,if_pos hin,scaled,model,unitBump.one_of_mem_closedBall hdist,Complex.ofReal_one]
  · intro x
    change ‖chartProfile p (scaled r) x‖≤1
    by_cases hx : ‖x-p‖<1/4
    · simp only [chartProfile,if_pos hx,scaled,model,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg unitBump.nonneg]
      exact unitBump.le_one
    · rw [chartProfile,if_neg hx,norm_zero]; exact zero_le_one
  · intro i x
    change ‖chartProfile p (flatPartial (scaled r) i) x‖≤(K*shapeBound)/r
    by_cases hx : ‖x-p‖<1/4
    · rw [chartProfile,if_pos hx,scaled_partial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
      have he : ‖(Pi.single i 1 : Source)‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by
        by_cases hj : j=i
        · subst j; simp
        · simp [Pi.single_eq_of_ne hj])
      exact ((fderiv ℝ model _).le_opNorm _).trans (mul_le_mul (H _)
        ((basis_bound _).trans (mul_le_of_le_one_right shape_pos.le he)) (norm_nonneg _) hK)
    · rw [chartProfile,if_neg hx,norm_zero]; exact div_nonneg (mul_nonneg hK shape_pos.le) hr.le

end Ricci5.Kummer.FlatHodge
