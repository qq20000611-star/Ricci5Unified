import Ricci5.KummerMotionSlice

/-! # Mixed time-space derivatives and the differential of a moving map -/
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

theorem regular_near (d : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  ((d.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ h => h.differentiableAt (by simp)

theorem delta_smooth (d : ContDiffAt ℝ ∞ f z) (v : Z) :
    ContDiffAt ℝ ∞ (delta v f) z :=
  (d.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem mixed_delta (d : ContDiffAt ℝ ∞ f z) (v w : Z) :
    delta v (delta w f) z = delta w (delta v f) z := by
  have u := (d.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have b (u' v' : Z) : delta v' (delta u' f) z = fderiv ℝ (fderiv ℝ f) z v' u' := by
    unfold delta
    rw [fderiv_clm_apply u (differentiableAt_const _)]
    simp
  rw [b,b]
  exact (d.isSymmSndFDerivAt (by simp)).eq _ _

theorem mixed (d : ContDiffAt ℝ ∞ f z) (i : Index5) :
    clock (dx i f) z = dx i (clock f) z := by
  have a : dx i f =ᶠ[𝓝 z] delta (ax i) f := (regular_near d).mono fun _ h => dx_eq h i
  have b : clock f =ᶠ[𝓝 z] delta tau f := (regular_near d).mono fun _ h => clock_eq h
  rw [clock_eq ((dx_smooth d i).differentiableAt (by simp)),
    dx_eq (((delta_smooth d tau).congr_of_eventuallyEq b).differentiableAt (by simp))]
  change fderiv ℝ (dx i f) z tau = fderiv ℝ (clock f) z (ax i)
  rw [a.fderiv_eq,b.fderiv_eq]
  exact mixed_delta d _ _

def Follows (F : Map) (g : Family) (z : Z) :=
  ∀ i, HasDerivAt (fun s => F (s,z.2) i) (-(W (g z.1) (F z) i)) z.1

theorem jac_speed (hreg : RegularAt (g z.1) (F z)) (d : ContDiffAt ℝ ∞ F z) (e : ∀ᶠ y in 𝓝 z, Follows F g y)
    (i j : Index5) :
    HasDerivAt (fun s => J F (s,z.2) i j)
      (-((jac (W (g z.1)) (F z) * J F z) i j)) z.1 := by
  have h : DifferentiableAt ℝ (fun s => J F (s,z.2) i j) z.1 :=
    ((J_smooth d i j).differentiableAt (by simp)).comp (f:=fun s => (s,z.2)) z.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  refine h.hasDerivAt.congr_deriv ?_
  change clock (dx j (fun y => F y i)) z = _
  rw [mixed (contDiffAt_pi.mp d i)]
  have c : ContinuousAt (fun x => (z.1,x)) z.2 := by fun_prop
  have r : sl (clock (fun y => F y i)) z.1 =ᶠ[𝓝 z.2]
      fun x => (-1:ℝ) * W (g z.1) (sl F z.1 x) i := by
    filter_upwards [c.eventually e] with x u
    rw [neg_one_mul]
    exact (u i).deriv
  rw [dx,partial_germ_eq r,partial_scale,neg_one_mul]
  rw [partial_comp (f:=fun y => W (g z.1) y i) (W_diff hreg i)
    ((sl_smooth d).differentiableAt (by simp)),Matrix.mul_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun l _ => mul_comm _ _)

end Ricci5.Motion
