import Ricci5.KummerB2Linearized
import Ricci5.FibreDualSmooth
import Ricci5.FibreTraceDerivative

/-! # First derivatives of the contractions in the Bianchi gauge -/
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

open Ricci5.PeriodMoments.PeriodForm

open Bochner (inv_c2 scalarLap covHess)
namespace Normal
variable (n : Normal g x)
include n

theorem dinv (i p k) : D (fun y => (g y)⁻¹ p k) i x = 0 := by
  have d l := (inv_c2 n.reg l k).differentiableAt (by norm_num)
  have h : (fun y => ∑ l, g y p l * (g y)⁻¹ l k) =ᶠ[𝓝 x] fun _ => (1:Mx) p k := by
    filter_upwards [n.reg.positive] with y a
    rw [← Matrix.mul_apply,Matrix.mul_nonsing_inv _ a.det_pos.ne'.isUnit]
  rw [← n.contract (w:=fun l y => (g y)⁻¹ l k) d,partial_germ_eq h]
  simp

theorem contract_d {A : IX → IX → X → ℝ}
    (s : ∀ p k, DifferentiableAt ℝ (A p k) x) (i) :
    D (fun y => ∑ p, ∑ k, (g y)⁻¹ p k * A p k y) i x =
      ∑ p, D (A p p) i x := by
  have b p k := (inv_c2 n.reg p k).differentiableAt (by norm_num)
  have d p k := (b p k).fun_mul (s p k)
  rw [partial_sum (F:=fun p y => ∑ k, (g y)⁻¹ p k * A p k y)
      (fun p => DifferentiableAt.fun_sum fun k _ => d p k)]
  simp only [partial_sum (fun k => d _ k),partial_mul_at (b _ _) (s _ _),n.dinv,zero_mul,
    zero_add]
  simp [n.orth,Matrix.one_apply]

theorem trace_dd (s : MatC 2 T x) (i j) :
    D (D (fibreTrace g T) j) i x = ∑ k, second g T x i j k k := by
  have t : ∀ᶠ y in 𝓝 x, ∀ a b, DifferentiableAt ℝ (fun y => T y a b) y :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      ((s a b).eventually (by simp)).mono fun _ k => k.differentiableAt (by norm_num)
  have e : D (fibreTrace g T) j =ᶠ[𝓝 x]
      fun y => ∑ a, ∑ b, (g y)⁻¹ a b * nablaTensor g T y j a b :=
    (n.reg.near.and t).mono fun _ r => trace_d r.1 r.2 j
  rw [partial_germ_eq e]
  exact n.contract_d (fun a b => nabla_diff n.reg s j a b) i

theorem lap_trace (s : MatC 2 T x) :
    scalarLap g (fibreTrace g T) x = ∑ i, trace (second g T x i i) := by
  simp only [scalarLap,covHess,n.trace_dd s,n.zero,zero_mul,Finset.sum_const_zero,sub_zero]
  simp [n.orth,Matrix.one_apply,trace]

theorem bianchi_d (s : MatC 2 T x) (hs : ∀ i j, (second g T x i j)ᵀ=second g T x i j)
    (b : ∀ᶠ y in 𝓝 x, bianchi g T y = 0) : dBianchi (second g T x) = 0 := by
  ext i j
  have e : (fun y => ∑ a, ∑ c, (g y)⁻¹ a c * nablaTensor g T y a j c) =ᶠ[𝓝 x]
      fun y => (1/2) * D (fibreTrace g T) j y := by
    filter_upwards [b] with y h
    have u := congrFun h j
    change fibreDiv g T y j - _ = 0 at u
    change fibreDiv g T y j = _
    rw [sub_eq_zero.mp u]
    ring
  have r := partial_germ_eq e i
  rw [n.contract_d (A:=fun a c y => nablaTensor g T y a j c)
      (fun a c => nabla_diff n.reg s a j c),LocalMetric.partial_scale,n.trace_dd s] at r
  have z k : second g T x i k k j = second g T x i k j k :=
    congrFun (congrFun (hs i k) j) k
  simp only [dBianchi,z,Finset.sum_sub_distrib,← Finset.sum_div,Matrix.zero_apply]
  change (∑ k, second g T x i k j k) = _ at r
  rw [r]
  ring
end Normal

end Local
end Ricci5.Kummer.AxialGauge
