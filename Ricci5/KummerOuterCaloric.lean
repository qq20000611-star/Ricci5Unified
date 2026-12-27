import Ricci5.KummerOuterLiouville

/-! # Thermal derivatives of the extension across the singular axis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

theorem lift_perm {u : Word} (p : w.Perm u) (b : ℝ) (F : Field) :
    lift b F w = lift b F u := by
  have r : degree w = degree u ∧ jet R w = jet R u := by
    induction p with
    | nil => simp
    | cons i _ a => simp only [degree_cons,jet_cons,a,true_and]
    | swap i j l => simp only [degree_cons,jet_swap bandR.kernel j i,add_left_comm (cost j) (cost i),and_self]
    | trans _ _ a b => exact ⟨a.1.trans b.1,a.2.trans b.2⟩
  funext z; simp only [lift,r.1,r.2]

theorem derivative_match (h : Along i F G) {D : Field} (l : Derives T i H D)
    (a : ∀ z, z.1 < T → 0 < radius 0 z → F z = H z)
    (q : z.1 < T) (k : 0 < radius 0 z) : G z = D z := by
  have e : Tendsto (line z (dir i)) (𝓝 0) (𝓝 z) := by
    simpa using (line_diff z (dir i) 0).continuousAt.tendsto
  apply (h z).unique
  have d := l z q k
  unfold HasLineDerivAt at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [e.eventually (continuousAt_fst.eventually (gt_mem_nhds q)),
    e.eventually ((radius_cont 0).continuousAt.eventually (lt_mem_nhds k))] with t d c
  exact a _ d c

def Caloric (U : Tower) (T : ℝ) :=
  ∀ w, ∀ z : Y, z.1 ≤ T → U (w ++ [none]) z = ∑ i : Ix, U (w ++ [some i,some i]) z

theorem Ancient.caloric (r : Ancient T F) : Caloric (lift 1 F) T := by
  let L := lift 1 F
  have a : Coherent L := lift_along one_pos r.order
  have d : ∀ z : Y, z.1 < T → 0 < radius 0 z → L [] z = F z :=
    fun z h k => by rw [show L = lift 1 F from rfl,lift_value,r.identity h k one_pos]
  refine Outer.agreement (U:=fun w => L (w++[none]))
    (V:=fun w z => ∑ i : Ix, L (w++[some i,some i]) z)
    (fun i w => a i _) (fun i w y =>
      HasDerivAt.fun_sum (A:=fun j t => L (w++[some j,some j]) (line y (dir i) t))
        fun _ _ => a _ _ _) ?_
  intro y h k
  exact (derivative_match (a none []) r.dt d h k).trans ((r.equation y h k).trans
    (Finset.sum_congr rfl fun j _ => (derivative_match (a (some j) [some j]) (r.dxx j)
      (fun _ => derivative_match (a (some j) []) (r.dx j) d) h k).symm))

end Ricci5.Outer
