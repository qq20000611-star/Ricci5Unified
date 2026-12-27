import Ricci5.KummerMotionStraight

/-! # Spatial differential calculus for composable changes of frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

theorem jac_id (x : Space5) : jac id x = 1 := by
  ext i j
  change fderiv ℝ (fun y : Space5 => y i) x (Pi.single j 1) = _
  rw [(hasFDerivAt_apply (𝕜:=ℝ) i x).fderiv]
  simp [Pi.single_apply,Matrix.one_apply]

theorem jac_near {P Q : Space5 → Space5} (h : P =ᶠ[𝓝 x] Q) : jac P x = jac Q x := by
  ext i j
  exact partial_germ_eq (f:=fun y => P y i) (h:=fun y => Q y i)
    (h.mono fun _ r => congrFun r _) j

theorem jac_comp {P Q : Space5 → Space5} (a : DifferentiableAt ℝ P x)
    (b : DifferentiableAt ℝ Q (P x)) :
    jac (Q ∘ P) x = jac Q (P x) * jac P x := by
  ext i j
  have c := differentiableAt_pi.mp b i
  change ∂₀ (fun y => Q (P y) i) j x = _
  rw [partial_comp (f:=fun y => Q y i) c a,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem J_comp (d : ContDiffAt ℝ ∞ F z) (r : ContDiffAt ℝ ∞ G (move F z)) :
    J (G ∘ move F) z = J G (move F z) * J F z :=
  jac_comp (P:=sl F z.1) (Q:=sl G z.1)
    ((sl_smooth d).differentiableAt (by simp)) ((sl_smooth r).differentiableAt (by simp))

theorem J_inv (d : ContDiffAt ℝ ∞ F z) (r : ContDiffAt ℝ ∞ G (move F z))
    (u : ∀ᶠ y in 𝓝 z, G (move F y) = y.2) :
    J G (move F z) * J F z = 1 := by
  have c : ContinuousAt (fun x => (z.1,x)) z.2 := by fun_prop
  rw [←J_comp d r]
  exact (jac_near (P:=sl (G ∘ move F) z.1) (Q:=id) (c.eventually u)).trans (jac_id _)

theorem basis_inv (d : ContDiffAt ℝ ∞ F z) (r : ContDiffAt ℝ ∞ G (move F z))
    (u : ∀ᶠ y in 𝓝 z, G (move F y) = y.2) : Basis F z := by
  have e := congrArg Matrix.det (J_inv d r u)
  rw [det_mul,det_one] at e
  apply isUnit_iff_ne_zero.mpr
  intro v
  simp [v] at e

theorem pull_comp (d : ContDiffAt ℝ ∞ F z) (r : ContDiffAt ℝ ∞ G (move F z)) (g : Family) :
    pull (G ∘ move F) g z.1 z.2 = pull F (pull G g) z.1 z.2 := by
  simp only [pull,Prod.mk.eta,J_comp d r,transpose_mul,Matrix.mul_assoc]
  rfl

end Ricci5.Motion
