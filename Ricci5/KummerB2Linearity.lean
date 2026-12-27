import Ricci5.KummerB2Kernel
import Ricci5.KummerB2TT

/-! # Linearity of the Lichnerowicz equation in normal coordinates -/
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

variable {U : X → Mx} (t : ℝ)

theorem nabla_add (d : EntryDiff T x) (e : EntryDiff U x) (i j k) :
    nablaTensor g (T+t • U) x i j k =
      nablaTensor g T x i j k + t * nablaTensor g U x i j k := by
  have h : D (fun y => T y j k + t * U y j k) i x =
      D (fun y => T y j k) i x + t * D (fun y => U y j k) i x := by
    rw [partial_add (d j k) ((e j k).const_mul _),LocalMetric.partial_scale]
  simp only [nablaTensor,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,h,mul_add,mul_left_comm _ t,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem MatC.near {S : X → Mx} (a : MatC 2 S x) : ∀ᶠ y in 𝓝 x, EntryDiff S y :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((a i j).eventually (by norm_num)).mono fun _ k => k.differentiableAt (by norm_num)

theorem second_add (r : RegularAt g x) (a : MatC 2 T x) (b : MatC 2 U x) (i j) :
    second g (T+t • U) x i j = second g T x i j + t • second g U x i j := by
  ext k l
  have e : (fun y => nablaTensor g (T+t • U) y j k l) =ᶠ[𝓝 x]
      fun y => nablaTensor g T y j k l + t*nablaTensor g U y j k l :=
    (a.near.and b.near).mono fun _ u => nabla_add t u.1 u.2 _ _ _
  unfold second
  rw [partial_germ_eq e,partial_add (nabla_diff r a j k l)
    ((nabla_diff r b j k l).const_mul t),LocalMetric.partial_scale]
  rfl

theorem curvature_add (R : Curv) (A B : Mx) :
    curvature R (A+t • B) = curvature R A + t • curvature R B := by
  ext i j
  simp only [curvature,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,mul_left_comm _ t,Finset.sum_add_distrib,Finset.mul_sum]

theorem Lich.add (r : RegularAt g x) (a : MatC 2 T x) (b : MatC 2 U x)
    (hT : Lich g T x) (hU : Lich g U x) : Lich g (T+t • U) x := by
  unfold Lich lap at *
  simp only [second_add t r a b,Pi.add_apply,Pi.smul_apply,curvature_add,
    Finset.sum_add_distrib,← Finset.smul_sum]
  rw [smul_add,smul_comm (2:ℝ) t]
  have e := congrArg (t • ·) hU
  rw [smul_sub,smul_neg,smul_zero] at e
  exact (show _ = _ + _ by abel).trans ((congrArg₂ (· + ·) hT e).trans (add_zero _))

theorem Lich.zero (g : X → Mx) (x : X) : Lich g 0 x := by
  have e i j : second g 0 x i j = 0 := by
    ext k l
    simp [second,nablaTensor]
  have f : curvature (RM g x) 0 = 0 := by ext i j; simp [curvature]
  simp [Lich,lap,e,f]

end Local
end Ricci5.Kummer.AxialGauge
