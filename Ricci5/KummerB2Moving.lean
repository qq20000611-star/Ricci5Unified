import Ricci5.KummerB2Move

/-! # Moving charts differentiate to the negative Lie derivative -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

variable {V : X → X} {f : Family}

private theorem product_rate {A B : ℝ → Mx} {a b : Mx}
    (u : ∀ i j, HasDerivAt (fun t => A t i j) (a i j) 0)
    (v : ∀ i j, HasDerivAt (fun t => B t i j) (b i j) 0) (i j) :
    HasDerivAt (fun t => (A t * B t) i j) ((a * B 0 + A 0 * b) i j) 0 := by
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => (u i k).mul (v k j)

theorem moving_rate (v : Vary g T f x) (s : Charts (move V) x) (i j) :
    HasDerivAt (fun t => pb (move V t) (f t) x i j)
      (T x i j - lieMetric g V x i j) 0 := by
  let J := fun t => jac (move V t) x
  let Dg : Mx := fun k l => T x k l - ∑ r, V x r * D (fun y => g y k l) r x
  have a := product_rate (A:=fun t => (J t)ᵀ) (B:=fun t => f t (move V t x))
    (a:=(-jac V x)ᵀ) (b:=Dg) (fun k l => move_jac s l k) (along v V)
  apply (product_rate (A:=fun t => (J t)ᵀ * f t (move V t x)) (B:=J) (b:=-jac V x)
    a (move_jac s) i j).congr_deriv
  simp only [J,move_zero,jac_id,id_eq,v.base,transpose_one,Matrix.mul_one,Matrix.one_mul,
    Matrix.add_apply,Matrix.mul_apply,transpose_apply,Matrix.neg_apply,lieMetric,jac,
    neg_mul,mul_neg,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  unfold Dg
  simp_rw [mul_comm (g x i _)]
  ring

theorem Deform.moving [FlatShape] (v : Deform g T x)
    (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ V y) :
    Deform g (fun y i j => T y i j - lieMetric g V y i j) x := by
  obtain ⟨f,hf⟩ := v
  have c := move_chart s
  have h : Vary g T f (move V 0 x) := by rw [move_zero]; exact hf
  refine ⟨(fun t => pb (move V t) (f t)),?_,c.smooth_metric h,c.positive h,c.flat h,?_⟩
  · funext y
    rw [pb,move_zero,jac_id,transpose_one,Matrix.one_mul,Matrix.mul_one,hf.base]
    rfl
  filter_upwards [hf.near,eventually_eventually_nhds.mpr s] with y a b
  exact moving_rate a (move_chart b)

end Local
end Ricci5.Kummer.AxialGauge
