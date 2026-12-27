import Ricci5.KummerB3SlotsRate

/-! # The full second covariant derivative relative to a different connection -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

variable {C : Connection}

theorem convert_grad (h : RegularAt f x) (r : ∀ i j k, C x i j k = C x j i k) (g : MetricField) :
    grad (LC f) g x = grad C g x - slots (excess C f x) (g x) := by
  funext i
  ext j k
  simp only [grad_apply,Pi.sub_apply,Matrix.sub_apply,slots,of_apply,excess,shifted h r,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

theorem diff_hess (C : Connection) (g : MetricField) (x : Space5) (a : D) :
    hess C g x a = diff₁ (grad C g) x a - twist (conn (C x) a) (grad C g x) := rfl

theorem difference_rate {A B E : Space5 → First D}
    (A' : ∀ i j k, DifferentiableAt ℝ (fun y => A y i j k) x)
    (B' : ∀ i j k, DifferentiableAt ℝ (fun y => B y i j k) x)
    (e : ∀ᶠ y in 𝓝 x, A y = B y - E y) (a : D) :
    diff₁ A x a = diff₁ B x a - diff₁ E x a := by
  funext i
  ext j k
  have u : (fun y => E y i j k) =ᶠ[𝓝 x] fun y => B y i j k - A y i j k :=
    e.mono fun y r => by simp only [r,Pi.sub_apply,Matrix.sub_apply,sub_sub_cancel]
  simp only [diff₁,of_apply,Pi.sub_apply,Matrix.sub_apply,partial_germ_eq u]
  simp only [partialDeriv,fderiv_fun_sub (B' _ _ _) (A' _ _ _),_root_.sub_apply,sub_sub_cancel]

theorem convert_hess (h : RegularAt f x) (r : Smooth C x)
    (q : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (a : D) :
    hess (LC f) g x a = hess C g x a -
      (slots (change C f x a) (g x) + slots (excess C f x) (grad C g x a) +
        twist (conn (excess C f x) a) (grad (LC f) g x)) := by
  have d : EntryDiff g x := fun i j => (q i j).differentiableAt (by norm_num)
  have dif {U : Connection} (v : Smooth U x) (i j k) :
      DifferentiableAt ℝ (fun y => grad U g y i j k) x := by
    simp_rw [grad_apply]
    apply (SpatialJet.partial_differentiable (q j k) i).sub
    exact DifferentiableAt.fun_sum fun l _ =>
      ((v.diff _ _ _).mul (d _ _)).add ((v.diff _ _ _).mul (d _ _))
  have e : ∀ᶠ y in 𝓝 x, grad (LC f) g y =
      grad C g y - slots (excess C f y) (g y) := by
    filter_upwards [h.near,r.symm] with y p t
    exact convert_grad p t _
  have u : ∀ A, twist (conn (LC f x) a) A =
      twist (conn (C x) a) A + twist (conn (excess C f x) a) A := by
    intro A
    funext i
    ext j k
    simp only [twist,conn,of_apply,Pi.add_apply,Matrix.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [LC,lc_sum h r]
    ring
  rw [diff_hess,diff_hess,difference_rate (dif (smooth_lc h)) (dif r) e,
    slots_covariant h r d,u,e.self_of_nhds,twist_sub]
  abel

end Ricci5.Kummer.Projection.Tensor.Coordinate
