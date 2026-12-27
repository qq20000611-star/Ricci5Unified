import Ricci5.KummerB2Isotopy

/-! # The infinitesimal pullback law and the full time-dependent Jacobian -/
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

variable {R : Maps} {f : Family}

namespace Isotopy

theorem pull_rate (r : Isotopy R x) (v : Vary g T f x) (i j) :
    HasDerivAt (fun s => pb (R s) (f s) x i j)
      (T x i j + lieMetric g (generator R) x i j) 0 := by
  let J := fun t => jac (R t) x
  let d := jac (generator R) x
  let H := fun t => f t (R t x)
  let B : Mx := fun k l => T x k l + ∑ m, generator R x m * D (fun y => g y k l) m x
  have a (k l) : HasDerivAt (fun t => ((J t)ᵀ * H t) k l)
      ((dᵀ * H 0 + (J 0)ᵀ * B) k l) 0 := by
    simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (u:=Finset.univ) fun m _ =>
      (r.jac_rate m k).mul (r.transport v m l)
  have b : HasDerivAt (fun t => ((J t)ᵀ * H t * J t) i j)
      (((dᵀ * H 0 + (J 0)ᵀ * B) * J 0 + (J 0)ᵀ * H 0 * d) i j) 0 := by
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => (a i k).mul (r.jac_rate k j)
  apply b.congr_deriv
  simp only [J,H,r.origin,jac_id,id_eq,v.base,transpose_one,Matrix.mul_one,Matrix.one_mul,
    d,Matrix.add_apply,Matrix.mul_apply,transpose_apply,lieMetric,jac,Finset.sum_add_distrib]
  unfold B
  simp_rw [mul_comm (g x i _)]
  ring

theorem marked_rate (r : Isotopy R x) (d : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t => F (R t x)) (jac F x *ᵥ generator R x) 0 := by
  have h := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 r.rate (by rw [r.origin]; rfl)
  apply h.congr_deriv
  funext i
  have z := expansion (fderiv ℝ (fun y => F y i) x) (generator R x)
  rw [fderiv_apply d] at z
  change _ = ∑ k, D (fun y => F y i) k x * generator R x k
  simp only [partialDeriv,fderiv_apply d]
  exact z.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end Isotopy

theorem Vary.fixed_pull [FlatShape] (v : Vary g T f (F x))
    (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y) (u : IsUnit (jac F x).det) :
    Vary (pb F g) (pb F T) (fun t => pb F (f t)) x := by
  have c : Charts (fun _ => F) x :=
    ⟨(continuousAt_snd.eventually s).mono fun z d =>
      contDiffAt_fst.prodMk (d.comp z contDiffAt_snd),u⟩
  refine ⟨by rw [v.base],c.smooth_metric v,c.positive v,c.flat v,?_⟩
  filter_upwards [s.self_of_nhds.continuousAt.eventually v.velocity] with y d
  intro i j
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _ =>
    (HasDerivAt.fun_sum (u:=Finset.univ) fun l _ =>
      (d l k).const_mul ((jac F y)ᵀ i l)).mul_const (jac F y k j)

end Local
end Ricci5.Kummer.AxialGauge

