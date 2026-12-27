import Ricci5.KummerKatoScreen

/-! # A divergence integral for fields supported radially only within the regular box -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

theorem density_eq (p : U =ᶠ[𝓝 (coords y)] V) : density U y = density V y := by
  have e (i : Fin 4) : (fun x => U x i) =ᶠ[𝓝 (coords y)] fun x => V x i :=
    p.mono fun _ k => congrFun k i
  simp only [density,divergence,vecNabla,dir,(e _).fderiv_eq,p.self_of_nhds]

theorem open_stokes (b : NormalFlux 1 V) (d : ∀ y ∈ regularBox 1, VD V (coords y))
    (h : ∀ y ∈ regularBox 1, r < y.1 → V (coords y) = 0) :
    Integrable (density V) μ ∧ (∫ y, density V y ∂μ) = 0 := by
  let Z : ℕ → VField := fun n => times (radial (cut2 n)) V
  have z : ∀ n x, Z n x = cut2 n (x 0) • V x := fun _ _ => rfl
  obtain ⟨n,u⟩ := exists_nat_gt r
  have a : Integrable (density (Z n)) μ ∧ (∫ y, density (Z n) y ∂μ) = 0 := by
    refine compact_stokes (b.cut z n) (fun y m =>
      times_diff (cut_differentiable n y) (d y m)) (r:=2*unit n) ?_
    intro x k
    rw [z,cut2,cutoff_outer ((le_div_iff₀ (unit_pos n)).mpr k.le)]
    simp
  have eq : density (Z n) =ᵐ[μ] density V := by
    filter_upwards [ae_box one_pos] with y m
    apply density_eq
    have c : Continuous euler := by unfold euler; fun_prop
    have q : euler (coords y) ∈ regularBox 1 := m
    filter_upwards [c.continuousAt.eventually ((open_box 1).mem_nhds q)] with x v
    rw [z]
    by_cases k : r < x 0
    · have j : coords (euler x) = x := by funext i; fin_cases i <;> rfl
      have w := h _ v k
      rw [j] at w
      rw [w,smul_zero]
    have l : x 0 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [cut2,cutoff_inner l,one_pow,one_smul]
  exact ⟨a.1.congr eq,(integral_congr_ae eq).symm.trans a.2⟩

theorem strict_test (b : NormalFlux 1 V) (d : ∀ y ∈ regularBox 1, VD V (coords y))
    (h : ∀ y ∈ regularBox 1, r < y.1 → V (coords y) = 0)
    (p : ∀ y ∈ regularBox 1, 0 ≤ density V y)
    (q : ∀ y ∈ regularBox 1, 0 < f (coords y) → 0 < density V y)
    (c : ∀ y ∈ regularBox 1, ContinuousAt f (coords y)) (m : y ∈ regularBox 1) :
    f (coords y) ≤ 0 := by
  have a := open_stokes b d h
  have g := (integral_eq_zero_iff_of_nonneg_ae ((ae_box one_pos).mono p) a.1).mp a.2
  have u : (fun y => max (f (coords y)) 0) =ᵐ[volume.restrict (regularBox 1)] fun _ => 0 := by
    apply ae_regularBox one_pos le_rfl
    filter_upwards [ae_box one_pos,g] with y l j
    exact max_eq_right (le_of_not_gt fun t => (q _ l t).ne j.symm)
  have e := Measure.eqOn_open_of_ae_eq u (open_box _)
    (fun x v => ContinuousAt.continuousWithinAt
      (((c x v).comp coords_cont.continuousAt).max continuousAt_const))
    continuousOn_const m
  exact max_eq_right_iff.mp e

end Ricci5.Kato
