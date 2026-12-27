import Ricci5.KummerSpatialLevi

/-! # Equality with the coordinate Riemann tensor, including all derivative terms -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix
variable {n : ℕ} {x y z p : R n} {A H : Mat n} {g h : R n → Mat n} {i j k l : Fin n}

variable (m : ∀ᶠ z in 𝓝 p, Regular (form ∘ g) (sharp ∘ g) z)
include m

theorem gamma_d (l i j k : Fin n) :
    dc (sharp (g p)) (spatial (form ∘ g) p) (unit i) (unit j) (unit k) l =
      LocalMetric.partialDeriv (fun z => LocalMetric.christoffel g z l j k) i p := by
  have e : (fun z => LocalMetric.christoffel g z l j k) =ᶠ[𝓝 p]
      (fun z => lc (form ∘ g) (sharp ∘ g) z (unit j) (unit k) l) :=
    m.mono fun _ a => (gamma a _ _ _).symm
  let f := fun z => lc (form ∘ g) (sharp ∘ g) z (unit j) (unit k)
  have d : DifferentiableAt ℝ f p :=
    (((reg_lc m.self_of_nhds).clm_apply (contDiffAt_const (c:=unit j))).clm_apply
      (contDiffAt_const (c:=unit k))).differentiableAt one_ne_zero
  have t := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) l).hasFDerivAt.comp p d.hasFDerivAt
  rw [LocalMetric.partialDeriv,e.fderiv_eq]
  have h : fderiv ℝ (fun z => f z l) p (unit i) = fderiv ℝ f p (unit i) l :=
    DFunLike.congr_fun t.fderiv (unit i)
  exact (congrFun (reg_deriv m.self_of_nhds (unit i) (unit j) (unit k)) l).symm.trans h.symm

theorem gamma_prod (l i j k : Fin n) :
    lc (form ∘ g) (sharp ∘ g) p (unit i)
      (lc (form ∘ g) (sharp ∘ g) p (unit j) (unit k)) l =
    ∑ a, LocalMetric.christoffel g p a j k * LocalMetric.christoffel g p l i a := by
  rw [←expand (lc (form ∘ g) (sharp ∘ g) p (unit j) (unit k))]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,gamma m.self_of_nhds]

theorem riemann (l k i j : Fin n) :
    riem (spatial (form ∘ g) p) (sharp (g p)) (unit j) (unit k) (unit i) l =
      LocalMetric.riemann g p l k i j := by
  rw [riem,curve_apply,LocalMetric.riemann,Finset.sum_sub_distrib,Pi.sub_apply,Pi.add_apply,
    Pi.sub_apply,gamma_d m,gamma_d m,←gamma_prod m,←gamma_prod m]
  rw [add_sub_assoc]
  rfl

end Ricci5.Spatial
