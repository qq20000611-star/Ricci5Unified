import Ricci5.KummerBallBochner
import Ricci5.KummerRoughSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Forward continuity of the actual covector rough Laplacian on scale
balls. All connection terms use only the same coefficient tests as the
interior estimate. There are no smoothness assumptions beyond C². -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer
namespace Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice ChartCompactness
local notation "D" => partialDeriv
local notation "df" => fderiv ℝ
variable {v : E → E} {m : MetricField} {o : E} {R t α B L r : ℝ}

theorem Box.of_eqOn {S : Set E} {f g : E → ℝ}
    (h : Box S t α f B) (e : EqOn f g S) : Box S t α g B where
  nonneg := h.nonneg
  sup x hx := by rw [← e hx]; exact h.sup x hx
  osc x hx y hy := by rw [← e hx,← e hy]; exact h.osc x hx y hy

private theorem lip_box {f : E → ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < α) (hb : α < 1) (hn : 0 ≤ B)
    (val : ∀ x ∈ closedBall o R, |f x| ≤ B)
    (lip : ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R, |f x - f y| ≤ B * ‖x-y‖) :
    Box (closedBall o R) t α f (2*B) := by
  have b : B ≤ 2*B := by linarith
  refine ⟨hn.trans b,fun x hx => (val x hx).trans b,?_⟩
  intro x hx y hy
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one ht ht1 ha.le)).trans ?_
  by_cases near : ‖x-y‖ ≤ 1
  · have h : ‖x-y‖ ≤ ‖x-y‖ ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x-y)) near ha.le hb.le
    exact (lip x hx y hy).trans (mul_le_mul b h (norm_nonneg _) (hn.trans b))
  · refine (abs_sub _ _).trans ((add_le_add (val x hx) (val y hy)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (hn.trans b) (Real.one_le_rpow (le_of_not_ge near) ha.le)

private theorem axis_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : E →L[ℝ] V) (i : I) : ‖T (Pi.single i 1)‖ ≤ ‖T‖ := by
  simpa only [Pi.norm_single,norm_one,mul_one] using T.le_opNorm (Pi.single i 1)

private theorem first_entry {x : E} (h : ContDiffAt ℝ 2 v x) (j k : I) :
    df v x (Pi.single k 1) j = D (entries v j) k x :=
  (linear_partial (ContinuousLinearMap.proj j : E →L[ℝ] ℝ)
    (h.differentiableAt (by norm_num)) k).symm

private theorem second_entry {x : E} (h : ContDiffAt ℝ 2 v x) (j k i : I) :
    df (df v) x (Pi.single i 1) (Pi.single k 1) j = D (D (entries v j) k) i x := by
  let T : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ E (Pi.single k 1 : E))
  have e : (fun y => T (df v y)) =ᶠ[𝓝 x] D (entries v j) k := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact first_entry hy j k
  have d := ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  exact (linear_partial T d i).symm.trans (partial_germ_eq e i)

theorem OnBall.forward_combined (h : OnBall v o R α B) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < α) (hb : α < 1) :
    Combined v (closedBall o R) t α (2*B) := by
  have hn := (norm_nonneg _).trans (h.value o (mem_closedBall_self hR))
  intro j
  constructor
  · apply lip_box ht ht1 ha hb hn
    · exact fun x hx => (norm_le_pi_norm (v x) j).trans (h.value x hx)
    · intro x hx y hy
      exact (norm_le_pi_norm (v x - v y) j).trans
        ((convex_closedBall o R).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz => (h.reg z hz).differentiableAt (by norm_num)) h.grad hy hx)
  · intro i
    change Box _ _ _ (D (entries v j) i) _
    apply lip_box ht ht1 ha hb hn
    · intro x hx
      rw [← first_entry (h.reg x hx)]
      exact (norm_le_pi_norm _ j).trans ((axis_bound (df v x) i).trans (h.grad x hx))
    · intro x hx y hy
      rw [← first_entry (h.reg x hx),← first_entry (h.reg y hy)]
      have d := (convex_closedBall o R).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((h.reg z hz).fderiv_right (m:=1) (by norm_num)).differentiableAt
          (by norm_num)) h.second hy hx
      exact (norm_le_pi_norm ((df v x - df v y) (Pi.single i 1)) j).trans
        ((axis_bound (df v x - df v y) i).trans d)

theorem OnBall.forward_second (h : OnBall v o R α B) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < α) (j k i : I) :
    Box (closedBall o R) t α (D (D (entries v j) k) i) B := by
  have hn := (norm_nonneg _).trans (h.value o (mem_closedBall_self hR))
  have bound (T : E →L[ℝ] E →L[ℝ] E) :
      |T (Pi.single i 1) (Pi.single k 1) j| ≤ ‖T‖ :=
    (norm_le_pi_norm _ j).trans ((axis_bound _ k).trans (axis_bound T i))
  refine ⟨hn,?_,?_⟩
  · intro x hx
    rw [← second_entry (h.reg x hx)]
    exact (bound _).trans (h.second x hx)
  · intro x hx y hy
    rw [← second_entry (h.reg x hx),← second_entry (h.reg y hy)]
    have d := h.osc x hx y hy
    erw [dist_eq_norm (df (df v) x) (df (df v) y),dist_eq_norm x y] at d
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one ht ht1 ha.le)).trans
      ((bound (df (df v) x - df (df v) y)).trans d)

/-- The leading coefficient contributes 32 L. The remaining factor
is the full first-order and zero-order connection estimate. -/
def forwardCost (L : ℝ) := 32*L + 2*loss L

theorem OnBall.forward (h : OnBall v o R α B) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (ha : 0 < α) (hb : α < 1)
    (reg : ∀ x ∈ closedBall o R, RegularAt m x)
    (co : ConnectionBounds m r (closedBall o R) t α L) (j : I) :
    Box (closedBall o R) t α (fun x => r * roughOne m v x j) (forwardCost L * B) := by
  have high : Box (closedBall o R) t α (leading m r v j) (4*(4*(2*L*B))) :=
    Box.sum (fun i => Box.sum (fun k =>
      (co.inverse i k).mul (h.forward_second hR ht ht1 ha j k i) ht) ht) ht
  have low := co.lower ht (h.forward_combined hR ht ht1 ha hb) j
  rw [show forwardCost L * B = 4*(4*(2*L*B)) + loss L * (2*B) by unfold forwardCost; ring]
  apply (high.sub low ht).of_eqOn
  intro x hx
  exact sub_eq_iff_eq_add.mpr (leading_eq (reg x hx) (v:=v)
    (fun l => contDiffAt_pi.mp (h.reg x hx) l) r j)

theorem forwardCost_nonneg (h : 0 ≤ L) : 0 ≤ forwardCost L := by
  unfold forwardCost loss
  positivity

theorem Box.vector {S : Set E} {w : E → E} (h : ∀ j, Box S t α (entries w j) B)
    (ht : 0 < t) :
    (∀ x ∈ S, ‖w x‖ ≤ B) ∧
    ∀ x ∈ S, ∀ y ∈ S, dist (w x) (w y) ≤ B / t^α * dist x y ^ α := by
  have hn := (h 0).nonneg
  refine ⟨fun x hx => (pi_norm_le_iff_of_nonneg hn).mpr fun j => (h j).sup x hx,?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (h j).holder ht x hx y hy

end Schauder.SecondOrder

namespace RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
variable {P : BackgroundScale} {patch : Resolved → SchauderPatch}
    {ν α δ M N R t L : ℝ} {u f : OneForm}

/-- The forward bound measures the right-hand side in the same patch
and with the correct two-unit shift of its weight. -/
theorem ChartSolution.forward (h : ChartSolution P patch ν δ u f)
    (y : Resolved) (hR : 0 ≤ R) (hr : R < δ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < α) (hb : α < 1) (b : (patch y).estimate P ν α R N u)
    (co : ConnectionBounds ((patch y).metric P) 1 (closedBall (patch y).center R) t α L)
    (j : I) : Box (closedBall (patch y).center R) t α
      (entries ((patch y).read P (ν+2) f) j) (forwardCost L * N) := by
  have sub : closedBall (patch y).center R ⊆ ball (patch y).center δ :=
    closedBall_subset_ball hr
  apply (OnBall.forward b hR ht ht1 ha hb
    (fun _ hx => (h.valid y).regular (ball_subset_closedBall (sub hx))) co j).of_eqOn
  intro x hx
  dsimp only [entries]
  rw [one_mul,h.equation y x (sub hx)]

theorem BallSolution.forward (h : BallSolution P patch ν α δ M N u f)
    (y : Resolved) (hR : 0 ≤ R) (hr : R < δ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < α) (hb : α < 1)
    (co : ConnectionBounds ((patch y).metric P) 1 (closedBall (patch y).center R) t α L)
    (j : I) : Box (closedBall (patch y).center R) t α
      (entries ((patch y).read P (ν+2) f) j) (forwardCost L * N) :=
  h.classical.forward y hR hr ht ht1 ha hb (h.bound y R hr) co j

end RealGeometry
end Ricci5.Kummer
