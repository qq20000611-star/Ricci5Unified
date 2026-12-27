import Ricci5.KummerRelabelSection

/-! # Axial second derivatives of vertical blocks by genuine line differentiation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {x : X} {t : ℝ} {F : Space X → Form (Space X)} {g : X → Form X}

variable {u w : X} {a b : ℝ → ℝ} {c : ℝ}

omit [FiniteDimensional ℝ X]
theorem axial (x : X) (t : ℝ) : HasDerivAt (fun s => (s,x)) axis t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)

theorem first_axis (m : DifferentiableAt ℝ F (t,x))
    (e : ∀ᶠ r in 𝓝 t, F (r,x) (up u) (up w) = a r) (j : HasDerivAt a c t) :
    fderiv ℝ F (t,x) axis (up u) (up w) = c :=
  (evald (evald (m.hasFDerivAt.comp_hasDerivAt t (axial x t)) (up u)) (up w)).unique
    (j.congr_of_eventuallyEq e)

theorem second_axis (m : ContDiffAt ℝ 2 F (t,x))
    (e : ∀ᶠ r in 𝓝 t, F (r,x) (up u) (up w) = a r)
    (j : ∀ r, HasDerivAt a (b r) r) (k : HasDerivAt b c t) :
    (spatial F (t,x)).dd axis axis (up u) (up w) = c := by
  have l : ContDiffAt ℝ 1 (fderiv ℝ F) (t,x) := m.fderiv_right (by norm_num)
  have d := (l.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (axial x t)
  refine (evald (evald (evald d axis) (up u)) (up w)).unique (k.congr_of_eventuallyEq ?_)
  filter_upwards [e.eventually_nhds,(axial x t).continuousAt.tendsto.eventually
    (m.eventually (by simp))] with r h n
  exact first_axis (n.differentiableAt (by norm_num)) h (j r)

end Ricci5.Relabel
