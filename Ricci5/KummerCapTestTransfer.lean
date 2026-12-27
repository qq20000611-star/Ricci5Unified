import Ricci5.KummerCapTestIdentity
import Ricci5.KummerCapTestSupported

/-! # First order representation of localized transverse moments with no boundary term at the bolt -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {w₀ : Fin 3 → ℝ}

theorem slope_off (q : ∀ x, r < x → u x = 0) (b : r < t) : deriv u t = 0 := by
  have e : u =ᶠ[𝓝 t] fun _ => 0 := (lt_mem_nhds b).mono q
  rw [e.deriv_eq,deriv_const']

theorem integrable_edge (ha : 0 < a) (h : NormalTensor a H) (d : ContDiff ℝ 1 u)
    (q : ∀ x, r < x → u x = 0) (w₀ : Fin 3 → ℝ) :
    Integrable (edge a u w₀ H) (metricEndVolume a a) := by
  let p := normal (representative ha w₀) h (u:=fun _ => 1) contDiff_const
  have c := (p.diff 0).continuous.comp (normal_cont a)
  have s : Continuous (fun y : EulerShell => normalS a y.1) :=
    (continuous_fst.sub continuous_const).sqrt
  apply supported ha (r:=r) (((d.continuous_deriv le_rfl |>.comp continuous_fst).mul
    ((ShellTests.speed_lift ha).continuous.comp s)).mul c)
  · intro y m
    have b : a < y.1 := m.1
    have e := discRoot_factored a (show 0≤normalS a y.1 from Real.sqrt_nonneg _)
    rw [normalR_S b.le] at e
    have z : current a (tensorMode a w₀) H (coords y) = p.lift (normalPoint a y) := by
      exact (one_smul ℝ _).symm.trans (p.represents y m)
    simp only [edge,speed,radialLength,inv_div,e,z,Pi.mul_apply,Function.comp_apply,normalR_S b.le]
  · intro y _ t
    rw [edge,slope_off q t,zero_mul,zero_mul]

theorem transfer (ha : 0 < a) (h : NormalTensor a H) (d : ContDiff ℝ 1 u)
    (q : ∀ x, r < x → u x = 0) (w₀ : Fin 3 → ℝ) :
    Integrable (bulk a u w₀ H) (metricEndVolume a a) ∧
    (∫ y, bulk a u w₀ H y ∂metricEndVolume a a) =
      -(∫ y, edge a u w₀ H y ∂metricEndVolume a a) := by
  obtain ⟨k,t⟩ := identity ha h d q w₀
  have e := integrable_edge ha h d q w₀
  have b : Integrable (bulk a u w₀ H) (metricEndVolume a a) := by
    simpa only [add_sub_cancel_right] using k.sub e
  rw [integral_add' b e] at t
  exact ⟨b,eq_neg_of_add_eq_zero_left t⟩

end Ricci5.CapTest
