import Ricci5.KummerA5Signed

/-! # Returning from the unit-amplitude model and r=√δ to the physical time strip -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {A M t r q : ℝ}

def par (p : Params) (t : ℝ) := Real.sqrt (p.T-t)
def relative (A : ℝ) (u : Errors p b) : Errors p b := A⁻¹ • u

theorem par_pos (h : t < p.T) : 0 < par p t := Real.sqrt_pos.mpr (sub_pos.mpr h)
theorem par_sq (h : t ≤ p.T) : par p t ^ 2 = p.T - t := Real.sq_sqrt (sub_nonneg.mpr h)
theorem par_time (h : t ≤ p.T) : p.T-par p t ^ 2 = t := by rw [par_sq h,sub_sub_cancel]
theorem par_lim (p : Params) : Tendsto (par p) (𝓝[<] p.T) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have v : Continuous (par p) := by unfold par; fun_prop
  refine ⟨?_,?_⟩
  · have y := (v.tendsto p.T).mono_left (show 𝓝[<] p.T ≤ 𝓝 p.T from nhdsWithin_le_nhds)
    rwa [show par p p.T = 0 by simp [par]] at y
  filter_upwards [self_mem_nhdsWithin] with t h using par_pos (show t < p.T from h)

theorem late_time (p : Params) :
    ∀ᶠ t in 𝓝[<] p.T, t ∈ p.I ∧ t < p.T ∧ 0 < par p t ∧ par p t ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsLT p.span,(par_lim p).eventually (Ioo_mem_nhdsGT zero_lt_one)]
    with t h y
  exact ⟨⟨h.1.le,h.2.le⟩,h.2,y.1,y.2.le⟩

theorem par_rpow (h : t < p.T) (q : ℝ) :
    par p t ^ q = (p.T-t)^(q/2) := by
  rw [←par_sq h.le,←Real.rpow_two (par p t),←Real.rpow_mul (par_pos h).le,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem par_k (h : t < p.T) :
    par p t ^ p.k = (p.T-t)^((p.m:ℝ)+1/2) := by
  rw [←Real.rpow_natCast,par_rpow h,Params.k,Params.n]
  push_cast; congr 1; ring

theorem relative_bound (a : 0 < A) {e : Errors p b} (m : ‖e‖ ≤ M*A) :
    ‖relative A e‖ ≤ M := by
  rw [relative,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),←div_eq_inv_mul]
  exact (div_le_iff₀ a).mpr m

theorem correct_scale (a : 0 < A) (e : Errors p b) : corrected A e = A • corePair (relative A e) := by
  ext i j x
  simp only [corrected,corePair,seed,fields,relative,Pi.add_apply,Pi.smul_apply,
    Space.raw_smul,smul_eq_mul,one_mul,mul_add,mul_inv_cancel_left₀ a.ne']

theorem correct_one (e : Errors p b) : corrected 1 e = corePair e := rfl

def rootAt (A : ℝ) (e : Errors p b) (c x t : ℝ) :=
  crossing (relative A e) c x (par p t)
def seedAt (p : Params) (b : Pattern) (c x t : ℝ) :=
  crossing (0 : Errors p b) c x (par p t)

def across (A : ℝ) (e : Errors p b) (c x t s : ℝ) (i : Fin 2) :=
  A⁻¹ * (p.T-t)^(-((p.m:ℝ)+1/2)) *
    corrected A e i .v (t,rootAt A e c x t + (p.T-t)*s)

theorem across_eq (h : t < p.T) (a : 0 < A) (e : Errors p b) (c x s : ℝ) :
    across A e c x t s = magnify (relative A e) c x (par p t) s := by
  ext i
  simp only [across,magnify,probe,par_k h,par_sq h.le,sub_sub_cancel,
    correct_scale a,Pi.smul_apply,smul_eq_mul,rootAt,Real.rpow_neg (sub_nonneg.mpr h.le)]
  field_simp

end Ricci5.Kummer.Terminal
