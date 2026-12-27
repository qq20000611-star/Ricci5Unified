import Ricci5.KummerB4FrameInvariance

/-! # Self-adjointness of the curvature contraction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] {g : Jet V} {b : Sharp V}

namespace Green
variable {a : Frame V ι} (m : g.Metric b) (s : Ortho a b)
include m s

theorem action_orthogonal (h : Jet V) (x y : V) :
    rmAct a g b h x y =
      ∑ i, ∑ j, h.val (a.e i) (a.e j) * g.val (riem g b x y (a.e j)) (a.e i) := by
  unfold Ortho at s
  unfold rmAct
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := congrArg (fun z => h.val z (a.e j)) (a.expand (riem g b x y (a.e j)))
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,m.tr_term,s] at e
  rw [s,←e]
  simp only [mul_comm]

omit m s in
theorem pair_swap (f : ι → ι → κ → κ → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

def components (h : Form V) (x y : V) := h x y

theorem adjoint (h z : Jet V) :
    contract a (rmAct a g b h) (components z.val) =
      contract a (rmAct a g b z) (components h.val) := by
  simp only [contract,components,action_orthogonal m s,Finset.sum_mul]
  rw [pair_swap]
  repeat' (refine Finset.sum_congr rfl ?_; intro _ _)
  rw [m.pair]
  ring

theorem lich_test {h z : Jet V} (u : ∀ x y, ricci a g b x y = 0) (t : z.Sym) :
    contract a (lich a g b h) (components z.val) =
    contract a (rough a g b h) (components z.val) +
      2*contract a (rmAct a g b z) (components h.val) := by
  rw [←adjoint m s h z,two_mul,←add_assoc]
  have v := transpose a (B:=components z.val) t.base (rmAct a g b h)
  simp only [contract,flat_lich a u,add_mul,Finset.sum_add_distrib] at v ⊢
  rw [v]
end Green

end Ricci5.Kummer.Residual
