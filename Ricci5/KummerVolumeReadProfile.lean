import Ricci5.KummerExactCutOperator
import Ricci5.KummerVolumeReadRate

/-! # A smooth radial test class closed under normalized area differentiation -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.VolumeRead

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open ALE (amp rad sign)
variable {A B : ℝ → ℝ} {G G' : ℝ → Space4 → Mat4}

open ALE (weight E Rate)
variable {c : ℝ} {i j : Fin 4}

open scoped ContDiff
variable {p q : Pair}

structure Profile where
  coeff : Fin 4 → Fin 4 → Pair → ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (coeff i j)
  off : ∀ i j p, 8 < p.1 → coeff i j p = 0

namespace Profile

variable (L : Profile)

def first (w₀ : Spin) : Profile where
  coeff i j p := ExactCut.shape p.1 * modeMatrix w₀ i j
  smooth _ _ := (ExactCut.shape_smooth.comp contDiff_fst).mul contDiff_const
  off _ _ _ e := by rw [ExactCut.shape_off e,zero_mul]

def step : Profile where
  coeff i j p := (1-2*p.2+slip i j*p.2) * L.coeff i j p +
    fderiv ℝ (L.coeff i j) p (velocity p)
  smooth i j := by
    have d : ContDiff ℝ ∞ (fderiv ℝ (L.coeff i j)) := (L.smooth i j).fderiv_right (by simp)
    have h := L.smooth i j
    have s : ContDiff ℝ ∞ velocity := by unfold velocity; fun_prop
    exact (((contDiff_const.sub (contDiff_const.mul contDiff_snd)).add
      (contDiff_const.mul contDiff_snd)).mul h).add (d.clm_apply s)
  off i j p e := by
    have z : L.coeff i j =ᶠ[𝓝 p] fun _ => 0 :=
      (continuous_fst.continuousAt.eventually (lt_mem_nhds e)).mono (L.off i j)
    rw [L.off i j p e,z.fderiv_eq,fderiv_const_apply,_root_.zero_apply,mul_zero,add_zero]

theorem bounded : ∃ M : ℝ, 0 < M ∧ ∀ i j b w, 0 < b → |L.coeff i j (args b w)| ≤ M := by
  let S : Set Pair := Icc 0 8 ×ˢ Icc 0 1
  have l : ∀ z : Fin 4 × Fin 4, ∃ M, ∀ p ∈ S, ‖L.coeff z.1 z.2 p‖ ≤ M :=
    fun z => (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (L.smooth z.1 z.2).continuous.continuousOn
  choose M h using l
  obtain ⟨N,m⟩ := (Set.finite_range M).bddAbove
  refine ⟨max N 1,by positivity,fun i j b w g => ?_⟩
  by_cases k : 8 < (args b w).1
  · rw [L.off _ _ _ k,abs_zero]; positivity
  have t := args_mem g w
  rw [←Real.norm_eq_abs]
  exact (h (i,j) _ ⟨⟨t.1.le,le_of_not_gt k⟩,t.2⟩).trans
    ((m (Set.mem_range_self (i,j))).trans (le_max_left _ _))

end Profile

end Ricci5.VolumeRead
