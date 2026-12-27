import Ricci5.KummerDerivativeSample
import Ricci5.KummerScaledOscillation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A bound by values and a small multiple of the optimal scaled
first derivative norm, on every admissible box. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
variable {O : Set E} {o c : E} {R t α A U F δ η ε K : ℝ}
  {u : I → E → ℝ} {a : Coefficients}

structure LocalField (O : Set E) (o : E) (R U : ℝ) (u : I → E → ℝ) : Prop where
  radius : 0<R
  nonneg : 0≤U
  domain : IsOpen O
  inside : closedBall o R ⊆ O
  smooth : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O
  bound : ∀ j p, p∈closedBall o R → |u j p|≤U

theorem LocalField.grad (h : LocalField O o R U u) (j i : I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartGrad u j i) O := by
  intro p hp
  have d := (h.smooth j p hp).contDiffAt (h.domain.mem_nhds hp)
  exact ((d.fderiv_right (m:=((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply
    (contDiffAt_const (c:=Pi.single i (1:ℝ)))).contDiffWithinAt

theorem LocalField.diff (h : LocalField O o R U u) (j : I) {p : E} (hp : p ∈ closedBall o R) :
    DifferentiableAt ℝ (u j) p :=
  ((h.smooth j _ (h.inside hp)).contDiffAt (h.domain.mem_nhds (h.inside hp))).differentiableAt (by simp)

theorem LocalField.gradient_diff (h : LocalField O o R U u) (j i : I) {p : E}
    (hp : p ∈ closedBall o R) : DifferentiableAt ℝ (chartGrad u j i) p :=
  ((h.grad j i _ (h.inside hp)).contDiffAt (h.domain.mem_nhds (h.inside hp))).differentiableAt (by simp)

theorem small_step (ha : 0<α) (he : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ 16*δ^α≤η := by
  have ct : ContinuousAt (fun z : ℝ => 16*z^α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr ha.le))
  have at0 : 16*(0:ℝ)^α < η := by simpa [Real.zero_rpow ha.ne'] using! he
  obtain ⟨s,hs,sub⟩ := Metric.eventually_nhds_iff.mp (ct.eventually (gt_mem_nhds at0))
  refine ⟨min (s/2) 1,lt_min (half_pos hs) one_pos,min_le_right _ _,le_of_lt (sub ?_)⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (lt_min (half_pos hs) one_pos)]
  exact (min_le_left _ _).trans_lt (half_lt_self hs)

theorem LocalField.small_gradient (h : LocalField O o R U u)
    (ha : 0<α) (ha' : α<1) (fit : Fits o R c t)
    (H : InteriorBounds (chartGrad u) o R α A)
    (hδ : 0<δ) (hs : δ≤1) (hη : 16*δ^α≤η)
    (j i : I) (p : E) (hp : p∈closedBall c (2*t)) :
    |chartGrad u j i p| ≤ (2*U/δ + η*A)/t := by
  have ht := fit.1
  have sub : closedBall p (δ*t) ⊆ closedBall c (3*t) := by
    intro q hq
    rw [mem_closedBall] at hp hq ⊢
    linarith [dist_triangle q p c,mul_le_mul_of_nonneg_right hs ht.le]
  have near := sub (mem_closedBall_self (mul_pos hδ ht).le)
  have hB := H.enlarge fit ha ha' j i
  have amp := interpolate (p:=p) (f:=u j) ht hδ ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) H.1)
    (fun _ hq => h.diff j (fit.outer (sub hq)))
    (fun _ hq => h.bound j _ (fit.outer (sub hq))) i (fun q hq => hB.2 q (sub hq) p near)
  rw [le_div_iff₀' ht]
  exact amp.trans (by linarith [mul_le_mul_of_nonneg_right hη H.1])

end SecondOrder
end Ricci5.Kummer.Schauder
