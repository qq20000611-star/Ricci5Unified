import Ricci5.KummerB3JetMatching
import Ricci5.KummerB3Horizontal

/-! # The Lie derivative of a general drift in product coordinates -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

open Ricci5.LocalMetric.OrthogonalSlice (lieMetric)

def covVector (C : Connection) (W : Space5 → Space5) (x : Space5) (i j : D) :=
  ∂ₓ (fun y => W y j) i x + ∑ k, C x i k j * W x k

theorem lie_covariant {C : Connection} (r : Smooth C x) (W : Space5 → Space5) (g : MetricField)
    (i j : D) :
    lieMetric g W x i j = ∑ k, (W x k*grad C g x k i j +
      covVector C W x i k*g x k j + covVector C W x j k*g x i k) := by
  have e :
      (∑ k, W x k * ∑ l, (C x k i l * g x l j + C x k j l * g x i l)) =
      (∑ k, (∑ l, C x i l k * W x l) * g x k j) +
      (∑ k, (∑ l, C x j l k * W x l) * g x i k) := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [r.symm.self_of_nhds l i,r.symm.self_of_nhds l j]; ring
  simp only [lieMetric,grad_apply,covVector,mul_sub,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib] at e
  linarith only [e]

theorem grad_delta (hf : RegularAt f x) (hg : RegularAt g x) (C : Connection) :
    grad C (delta f g) x = grad C g x - grad C f x := by
  funext a
  ext i j
  simp only [grad_apply,Pi.sub_apply,Matrix.sub_apply,delta,partialDeriv,
    fderiv_fun_sub (metric_diff hg i j) (metric_diff hf i j),_root_.sub_apply,
    mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

/-- The four components supplied for kν₀+Y, k=d₀+y. The scalar d₀ is
fibre independent, hence only the spatial derivatives of y appear. -/
structure DriftSlots (a : Gauge) (f : MetricField) (W : Space5 → Space5) (x : Space5) : Prop where
  normal : W x 0 = a.d₀+a.y
  vertical : ∀ i : I, W x i.succ = a.Y i
  dy : ∀ i : I, ∂ₓ (fun y => W y 0) i.succ x = a.dy i
  dY : ∀ i j : I, covVector (product f) W x i.succ j.succ = a.dY i j

variable {u : Point} {W : Space5 → Space5}

theorem metric_sum (q : Reads u.m f x) (r : Jets f g x u.h) :
    g x = u.m.base + u.h.h := by
  have e : g x - f x = u.h.h := r.value
  rw [← e,show u.m.base = f x from q.ambient.symm]
  abel

theorem total_first (q : Reads u.m f x) (r : Jets f g x u.h) (h : RegularAt g x) :
    grad (product f) g x = axial u.m.S + u.h.d := by
  have e := r.first
  rw [grad_delta q.block.regular h,product_grad q.block,q.axial] at e
  rw [← e]
  abel

theorem lie_drift (q : Reads u.m f x) (r : Jets f g x u.h) (h : RegularAt g x)
    (k : DriftSlots u.a f W x) (i j : I) :
    lieMetric g W x i.succ j.succ = u.extra i j := by
  have e (i : I) : covVector (product f) W x i.succ 0 = u.a.dy i := by
    simp [covVector,k.dy]
  rw [lie_covariant (smooth_product q.block.regular),split_sum,total_first q r h,metric_sum q r]
  simp only [e,k.normal,k.vertical,k.dY,Pi.add_apply,Matrix.add_apply,Slice.base,block_H,block_1,
    block_0,axial,Fin.cases_zero,Fin.cases_succ,Matrix.zero_apply,zero_add,
    Point.extra,Point.velocity,Point.metric,advect,lie,vertical,of_apply,Finset.sum_add_distrib,
    mul_comm (u.a.dy j),mul_comm (u.a.dY _ _)]
  ring

end Ricci5.Kummer.Projection.Tensor.Coordinate
