import Ricci5.KummerInteriorHessian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Closing the estimate removes the entire provisional derivative
norm. Its finiteness follows from local smoothness of the input. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
variable {O : Set E} {o c : E} {R t α A U F δ η ε K : ℝ}
  {u : I → E → ℝ} {a : Coefficients}

def budget (K δ U F : ℝ) := 2*(1+2*K)*(2*U/δ+F)

theorem Estimate.close (e : Estimate α ε K δ η) (h : LocalField O o R U u)
    (coef : CoefficientBounds a o R α ε) (hF : 0≤F)
    (control : RowControl a u o R α F η) :
    InteriorBounds (chartGrad u) o R α (budget K δ U F) := by
  obtain ⟨A,H,least⟩ := least_interior_bound
    (finite_interior_bound h.radius e.lo e.hi h.domain h.inside h.smooth)
  have u0 := h.nonneg
  have hA := H.1
  have hη := e.eta
  have hδ := e.step
  have hK := e.pos
  let M := 2*U/δ+η*A
  let B := K*(2*U/δ+F+2*η*A)
  have hM : 0≤M := by dsimp [M]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have better : InteriorBounds (chartGrad u) o R α (M+2*B) := by
    refine ⟨by positivity,fun c t fit j i => ?_⟩
    have ht := fit.1
    have sub : closedBall c (t/2) ⊆ closedBall c t :=
      closedBall_subset_closedBall (by linarith)
    have sub' : closedBall c t ⊆ closedBall c (2*t) :=
      closedBall_subset_closedBall (by linarith)
    constructor
    · intro p hp
      have amp := h.small_gradient e.lo e.hi fit H hδ e.small e.absorb j i p (sub' (sub hp))
      exact ((le_div_iff₀' ht).mp amp).trans (by dsimp only [M]; linarith)
    · intro p hp q hq
      have z := gradient_osc (f:=chartGrad u j i) ht e.lo e.hi hB
        (fun _ hx => h.gradient_diff j i (inside_double fit (sub' (sub hx))))
        (fun k x hx => (e.hessian h coef hF control H fit j i k).1 x (sub hx)) hp hq
      exact z.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
  have le : A ≤ budget K δ U F := by
    have eq : (1+4*K)*η*A=(1/2)*A := by rw [e.balance]
    have hmin := least _ better
    dsimp only [M,B] at hmin
    unfold budget
    linarith
  refine ⟨hA.trans le,fun c t fit j i => ?_⟩
  obtain ⟨b,d⟩ := H.2 c t fit j i
  exact ⟨fun x hx => (b x hx).trans le,fun x hx y hy =>
    (d x hx y hy).trans (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (norm_nonneg _) _))⟩

end SecondOrder
end Ricci5.Kummer.Schauder
