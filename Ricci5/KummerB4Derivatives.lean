import Ricci5.KummerB4Jet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Realizing the symmetric spatial jets by Fréchet differentiation -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ray (p x : V) (t : ℝ) := p + t • x
@[simp] theorem ray_zero (p x : V) : ray p x 0 = p := by simp [ray]
theorem ray_diff (p x : V) : HasDerivAt (ray p x) x 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const x).const_add p

theorem line {f : V → E} {p : V} (h : DifferentiableAt ℝ f p) (x : V) :
    HasDerivAt (fun t => f (ray p x t)) (fderiv ℝ f p x) 0 := by
  have d := h.hasFDerivAt
  conv at d => arg 3; rw [←ray_zero p x]
  exact d.comp_hasDerivAt 0 (ray_diff p x)

theorem evald {a : ℝ → Lin V E} {d : Lin V E} {t : ℝ} (h : HasDerivAt a d t) (v : V) :
    HasDerivAt (fun s => a s v) (d v) t := by
  simpa using! h.clm_apply (hasDerivAt_const t v)

def spatial (f : V → Form V) (p : V) : Jet V :=
  (f p,fderiv ℝ f p,fderiv ℝ (fderiv ℝ f) p)

variable {p : V} {f : V → Form V}

theorem sym_d (h : DifferentiableAt ℝ f p)
    (hs : ∀ᶠ x in 𝓝 p, ∀ v w, f x v w = f x w v) (t v w : V) :
    fderiv ℝ f p t v w = fderiv ℝ f p t w v := by
  have eq : (fun r => f (ray p t r) v w) =ᶠ[𝓝 0] fun r => f (ray p t r) w v := by
    have hc : Tendsto (ray p t) (𝓝 0) (𝓝 p) := by simpa using (ray_diff p t).continuousAt.tendsto
    exact (hc.eventually hs).mono fun _ hx => hx v w
  exact ((evald (evald (line h t) v) w).congr_of_eventuallyEq eq.symm).unique
    (evald (evald (line h t) w) v)

theorem spatial_sym (h : ContDiffAt ℝ 2 f p)
    (hs : ∀ᶠ x in 𝓝 p, ∀ v w, f x v w = f x w v) : (spatial f p).Sym := by
  refine ⟨hs.self_of_nhds,sym_d (h.differentiableAt (by norm_num)) hs,?_,
    h.isSymmSndFDerivAt (by simp)⟩
  intro t x v w
  have c : ContDiffAt ℝ 1 (fderiv ℝ f) p := h.fderiv_right (by norm_num)
  have hd := evald (line (c.differentiableAt one_ne_zero) t) x
  have hc : Tendsto (ray p t) (𝓝 0) (𝓝 p) := by simpa using (ray_diff p t).continuousAt.tendsto
  have eq : (fun r => fderiv ℝ f (ray p t r) x v w) =ᶠ[𝓝 0]
      fun r => fderiv ℝ f (ray p t r) x w v := by
    filter_upwards [hc.eventually (h.eventually (by simp)),hc.eventually hs.eventually_nhds]
      with r hr e
    exact sym_d (hr.differentiableAt (by norm_num)) e x v w
  exact ((evald (evald hd v) w).congr_of_eventuallyEq eq.symm).unique (evald (evald hd w) v)

theorem ray_tendsto (p t : V) : Tendsto (ray p t) (𝓝 0) (𝓝 p) := by
  simpa using (ray_diff p t).continuousAt.tendsto

end Ricci5.Kummer.Residual
