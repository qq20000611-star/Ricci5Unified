import Ricci5.KummerB2Linearity

/-! # The Bianchi source for an arbitrary parameter velocity -/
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

variable {U : X → Mx}

theorem bianchi_add (r : RegularAt g x) (a : EntryDiff T x) (b : EntryDiff U x) (t : ℝ) :
    bianchi g (T+t • U) x = bianchi g T x + t • bianchi g U x := by
  have d : EntryDiff (T+t • U) x := fun i j => (a i j).add ((b i j).const_smul t)
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bianchi,trace_d r d,trace_d r a,
    trace_d r b,fibreDiv,nabla_add t a b,mul_add,mul_left_comm _ t,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem bianchi_sum {α : Type*} {T : α → X → Mx} (r : RegularAt g x)
    (a : ∀ i, EntryDiff (T i) x) (s : Finset α) (w : α → ℝ) :
    bianchi g (∑ i ∈ s, w i • T i) x = ∑ i ∈ s, w i • bianchi g (T i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    funext i
    have e : fibreTrace g 0 = fun _ => 0 := by funext y; simp [fibreTrace]
    simp [bianchi,fibreDiv,e,nablaTensor]
  | @insert i s h ih =>
    have d : EntryDiff (∑ i ∈ s, w i • T i) x := by
      intro j k
      simp only [Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply]
      exact DifferentiableAt.fun_sum fun l _ => (a l j k).const_smul (w l)
    rw [Finset.sum_insert h,Finset.sum_insert h,add_comm (w i • T i),
      bianchi_add r d (a i),ih,add_comm]

def changeRate {m : ℕ} (M : MetricFamily 4 m) (P : Param 2 → Param m)
    (u : Param 2) (a : Fin 2) : X → Mx :=
  fun y i j => D (fun r => M (P r) y i j) a u

theorem changeRate_eq {m : ℕ} {M : MetricFamily 4 m} {P : Param 2 → Param m}
    {V : GaugeFamily 4 m} {u : Param 2} (r : FamilyRegular M V P u x) (a : Fin 2) :
    changeRate M P u a =ᶠ[𝓝 x]
      ∑ l, ShiftedSlice.speed P u a l • ShiftedSlice.variation M l (P u) := by
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually r.near] with y hy
  ext i j
  simp only [changeRate,Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact path_comp (hy.marked.point.param i j) r.marked.point.phase a

theorem source {m : ℕ} {M : MetricFamily 4 m} {P : Param 2 → Param m}
    {V : GaugeFamily 4 m} {u : Param 2} (r : FamilyRegular M V P u x) (a : Fin 2) :
    bianchi (M (P u)) (changeRate M P u a) x =
      ∑ l, ShiftedSlice.speed P u a l • bianchi (M (P u)) (ShiftedSlice.variation M l (P u)) x := by
  funext j
  rw [bianchi_germ _ (changeRate_eq r a)]
  exact congrFun (bianchi_sum (T:=fun l => ShiftedSlice.variation M l (P u))
    r.fibre r.variation Finset.univ (ShiftedSlice.speed P u a)) j

end Local
end Ricci5.Kummer.AxialGauge
