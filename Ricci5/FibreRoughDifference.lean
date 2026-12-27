import Ricci5.FibreTraceDerivative

/-! Local linearity of the rough Laplace operator on covectors. The
fields only need two derivatives at the point in question. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
variable {d : ℕ} {g T U : CoordinateSpace d → CoordinateMatrix d}
  {p : CoordinateSpace d} {v w : CoordinateSpace d → CoordinateSpace d}

theorem nabla_local_congr (h : T =ᶠ[𝓝 p] U) (i j k : Fin d) :
    nablaTensor g T p i j k = nablaTensor g U p i j k := by
  have e : (fun y => T y j k) =ᶠ[𝓝 p] (fun y => U y j k) :=
    h.mono fun y hy => by dsimp; rw [hy]
  simp only [nablaTensor,partialDeriv,e.fderiv_eq,h.self_of_nhds]

theorem grad_one_difference (g : CoordinateSpace d → CoordinateMatrix d)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => v y i) p)
    (b : ∀ i, ContDiffAt ℝ 2 (fun y => w y i) p) :
    gradOne g (v-w) =ᶠ[𝓝 p] gradOne g v - gradOne g w := by
  filter_upwards [eventually_all.mpr fun i => (a i).eventually (by norm_num),
    eventually_all.mpr fun i => (b i).eventually (by norm_num)] with y s t
  ext i j
  have av := (s j).differentiableAt (by norm_num)
  have bw := (t j).differentiableAt (by norm_num)
  simp only [gradOne,connOne,Pi.sub_apply,Matrix.sub_apply,sub_d av bw,mul_sub,Finset.sum_sub_distrib]
  ring

theorem rough_one_difference (h : RegularAt g p)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => v y i) p)
    (b : ∀ i, ContDiffAt ℝ 2 (fun y => w y i) p) :
    roughOne g (v-w) p = roughOne g v p - roughOne g w p := by
  funext j
  simp only [roughOne,nabla_local_congr (grad_one_difference g a b),
    nabla_sub (grad_diff h a) (grad_diff h b),mul_sub,Finset.sum_sub_distrib,Pi.sub_apply]

end Ricci5.LocalMetric.ShiftedSlice
