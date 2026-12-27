import Ricci5.KummerInteriorWindows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A local C¹ field has bounded Hölder seminorm on the closed cube if its
derivative is bounded there. Smooth local forms thus supply a finite starting
bound; the value of this provisional bound never enters the a priori estimate. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

def chartGrad (u : I → E → ℝ) (j i : I) := LocalMetric.partialDeriv (u j) i

theorem smooth_cube_holder (f : Field) (o : E) (R : ℝ) {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ B : ℝ, 0≤B ∧ (∀ x∈closedBall o R, |f x|≤B) ∧ HolderOn f (closedBall o R) α B := by
  let S:=closedBall o R
  obtain ⟨M,hm⟩ := (isCompact_closedBall o R).exists_bound_of_continuousOn f.smooth.continuous.continuousOn
  obtain ⟨L,hl⟩ := (isCompact_closedBall o R).exists_bound_of_continuousOn (f.smooth.continuous_fderiv (by simp)).continuousOn
  let B:=2*max 0 M+max 0 L
  have hB : 0≤B := by dsimp [B]; positivity
  have hm' : 2*M≤B := by dsimp [B]; linarith [le_max_right 0 M,le_max_left 0 L]
  have hl' : L≤B := by dsimp [B]; linarith [le_max_right 0 L,le_max_left 0 M]
  have hu (x : E) (hx : x∈S) : |f x|≤M := hm x hx
  refine ⟨B,hB,fun x hx => (hu x hx).trans (by dsimp [B]; linarith [le_max_right 0 M,le_max_left 0 M,le_max_left 0 L]),?_⟩
  intro x hx y hy
  by_cases hd : ‖x-y‖≤1
  · have lip := (convex_closedBall o R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => f.diff z) hl hy hx
    exact lip.trans (mul_le_mul hl' (small_power (norm_nonneg _) hd ha ha'.le) (norm_nonneg _) hB)
  · have hp := Real.one_le_rpow (le_of_not_ge hd) ha.le
    have h := (abs_sub (f x) (f y)).trans (add_le_add (hu x hx) (hu y hy))
    nlinarith [mul_le_mul_of_nonneg_left hp hB]

theorem finite_interior_bound {O : Set E} {u : I → E → ℝ} {o : E} {R α : ℝ}
    (hR : 0<R) (ha : 0<α) (ha' : α<1) (hO : IsOpen O) (hi : closedBall o R⊆O)
    (hreg : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) :
    ∃ A, InteriorBounds (chartGrad u) o R α A := by
  choose v hv using fun j => extend_near_closed hO isClosed_closedBall hi (hreg j)
  have he (j i : I) {p : E} (hp : p∈closedBall o R) : chartGrad u j i p=(v j).d i p :=
    (LocalMetric.partial_germ_eq (hv j p hp) i).symm
  choose B hn hb hh using fun (j i : I) => smooth_cube_holder ((v j).d i) o R ha ha'
  let M:=∑ j, ∑ i, B j i
  have hm (j i : I) : B j i≤M := (Finset.single_le_sum (fun k _ => hn j k) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => hn k i) (Finset.mem_univ j))
  have hm0 := (hn 0 0).trans (hm 0 0)
  have hpow := Real.rpow_nonneg hR.le (1+α)
  refine ⟨(R+R^(1+α))*M,mul_nonneg (add_nonneg hR.le hpow) hm0,fun c t fit j i => ?_⟩
  have inc : closedBall c (t/2)⊆closedBall o R :=
    (closedBall_subset_closedBall (by linarith [fit.1] : t/2≤3*t)).trans fit.outer
  have h1 : t*M≤(R+R^(1+α))*M := mul_le_mul_of_nonneg_right (by linarith [fit.radius]) hm0
  have h2 : t^(1+α)*M≤(R+R^(1+α))*M :=
    mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow fit.1.le fit.radius (by linarith)).trans (by linarith)) hm0
  constructor
  · intro p hp
    rw [he _ _ (inc hp)]
    exact (mul_le_mul_of_nonneg_left ((hb j i _ (inc hp)).trans (hm j i)) fit.1.le).trans h1
  · intro p hp q hq
    rw [he _ _ (inc hp),he _ _ (inc hq)]
    have h := (hh j i _ (inc hp) _ (inc hq)).trans (mul_le_mul_of_nonneg_right (hm j i) (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      _ ≤ t^(1+α)*(M*‖p-q‖^α) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg fit.1.le _)
      _ = (t^(1+α)*M)*‖p-q‖^α := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _)

end Ricci5.Kummer.Schauder
