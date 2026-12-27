import Ricci5.KummerB4FlatSum

/-! # Reconstruct a single regular tensor and a single tail from component decompositions -/
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {J I K : Type*}


namespace Frame
variable (a : Frame V ι)
def unit (i j : ι) : Form V := (a.l i).smulRight (a.l j)
def assemble (q : ι → ι → ℝ) := ∑ i, ∑ j, q i j • a.unit i j

omit [FiniteDimensional ℝ V] in
theorem assemble_eval (T : Form V) : a.assemble (fun i j => T (a.e i) (a.e j)) = T := by
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  unfold assemble
  simp only [unit,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  conv => rhs; rw [←a.expand x,←a.expand y]
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul]; ring

omit [FiniteDimensional ℝ V] in
theorem assemble_sub (p q : ι → ι → ℝ) :
    a.assemble (fun i j => p i j - q i j) = a.assemble p - a.assemble q := by
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  simp only [assemble,sum_apply,smul_apply,sub_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib]

theorem assemble_bound {w : I → ℝ} {d : Grid I} {p : ι → ι → Points I → ℝ}
    (e : ∀ i, 0 ≤ w i) (k : ∀ i j, H d w (p i j)) :
    H d w (fun x => a.assemble (fun i j => p i j x)) := by
  apply H.sum e; intro i; apply H.sum e; intro j
  exact (k i j).linear (ContinuousLinearMap.toSpanSingleton ℝ (a.unit i j))

omit [FiniteDimensional ℝ V] in
theorem assemble_deriv {p : ι → ι → ℝ → ℝ} {q : ι → ι → ℝ}
    (e : ∀ i j, HasDerivAt (p i j) (q i j) 0) :
    HasDerivAt (fun x => a.assemble (fun i j => p i j x)) (a.assemble q) 0 :=
  HasDerivAt.fun_sum (F:=Form V) (u:=Finset.univ) (A:=fun i x => ∑ j, p i j x • a.unit i j)
    (A':=fun i => ∑ j, q i j • a.unit i j) fun i _ =>
    HasDerivAt.fun_sum (F:=Form V) (u:=Finset.univ) (A:=fun j x => p i j x • a.unit i j)
      (A':=fun j => q i j • a.unit i j) fun j _ => by
      let L : Lin ℝ (Form V) := ContinuousLinearMap.toSpanSingleton ℝ (a.unit i j)
      have t := L.hasFDerivAt.comp_hasDerivAt 0 (e i j)
      exact t
end Frame

end Ricci5.Kummer.Residual
