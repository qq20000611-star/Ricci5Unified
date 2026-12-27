import Ricci5.KummerB3Rate

/-! # Comparison with the chart Riemann and Ricci tensors -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
variable {C : Connection}

def curvature (C : Connection) (x : Space5) (k i a b : D) :=
  ∂ₓ (fun y => C y i b k) a x - ∂ₓ (fun y => C y i a k) b x +
    ∑ l, (C x a l k * C x i b l - C x b l k * C x i a l)

def contraction (C : Connection) (x : Space5) (i j : D) :=
  ∑ k, curvature C x k i k j

theorem excess_eq (h : RegularAt g x) (r : Smooth C x) (i j k : D) :
    (fun y => excess C g y i j k) =ᶠ[𝓝 x] fun y => LC g y i j k - C y i j k := by
  filter_upwards [h.near,r.symm] with y a b
  exact shifted a b _ _ _

theorem lc_sum (h : RegularAt g x) (r : Smooth C x) (i j k : D) :
    christoffel g x k i j = C x i j k + excess C g x i j k := by
  rw [excess,shifted h r.symm.self_of_nhds]
  unfold LC
  ring

theorem partial_lc (h : RegularAt g x) (r : Smooth C x) (a i j k : D) :
    ∂ₓ (fun y => christoffel g y k j i) a x =
      ∂ₓ (fun y => C y i j k) a x + change C g x a i j k +
        ∑ l, (C x a i l * excess C g x l j k + C x a j l * excess C g x i l k -
          C x a l k * excess C g x i j l) := by
  have e := gamma_rate h r a i j k
  rw [partial_germ_eq (excess_eq h r i j k)] at e
  rw [partial_germ_eq (h.near.mono fun _ t => christoffel_symm t k j i)]
  simp only [LC,partialDeriv,fderiv_fun_sub (gamma_diff h _ _ _) (r.diff _ _ _),
    _root_.sub_apply] at e
  unfold partialDeriv
  linarith only [e]

theorem curvature_eq (h : RegularAt g x) (r : Smooth C x) (k i a b : D) :
    riemann g x k i a b = curvature C x k i a b +
    (change C g x a i b k - change C g x b i a k +
      ∑ l, (excess C g x a l k * excess C g x i b l -
        excess C g x b l k * excess C g x i a l)) := by
  have v (l j : D) : excess C g x l j k = excess C g x j l k := by
    simp only [excess,shifted h r.symm.self_of_nhds,r.symm.self_of_nhds l j]
    exact congrArg (· - C x j l k) (christoffel_symm h k l j)
  have w (a l : D) : christoffel g x l a i = C x i a l + excess C g x i a l := by
    rw [christoffel_symm h l a i,lc_sum h r]
  simp only [riemann,curvature,partial_lc h r,w,lc_sum h r]
  have e :
      (∑ l, (C x a i l * excess C g x l b k + C x a b l * excess C g x i l k -
        C x a l k * excess C g x i b l)) -
      (∑ l, (C x b i l * excess C g x l a k + C x b a l * excess C g x i l k -
        C x b l k * excess C g x i a l)) +
      (∑ l, ((C x i b l + excess C g x i b l) * (C x a l k + excess C g x a l k) -
        (C x i a l + excess C g x i a l) * (C x b l k + excess C g x b l k))) =
      (∑ l, (C x a l k * C x i b l - C x b l k * C x i a l)) +
      ∑ l, (excess C g x a l k * excess C g x i b l -
        excess C g x b l k * excess C g x i a l) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [v l a,v l b,r.symm.self_of_nhds b a,r.symm.self_of_nhds a i,r.symm.self_of_nhds b i]
    ring
  linarith only [e]

theorem ricci_eq (h : RegularAt g x) (r : Smooth C x) (i j : D) :
    ricci g x i j = contraction C x i j +
      ricciChange (excess C g x) (change C g x) i j := by
  rw [ricci,contraction,ricciChange,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => curvature_eq h r _ _ _ _

end Ricci5.Kummer.Projection.Tensor.Coordinate
