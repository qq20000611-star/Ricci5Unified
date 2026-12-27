import Ricci5.KummerA3ShellInputs

/-! # A single set of scalar samples for vector-valued first jets -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Metric
variable {D V : Type} [PseudoMetricSpace D] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : Type*} {u : I → D → V} {α H e : ℝ}

abbrev UnitDual (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ↥(closedBall (0 : V →L[ℝ] ℝ) 1)

def scalar (v : D → V) (x : D × UnitDual V) := x.2.val (v x.1)

theorem scalar_norm (x : UnitDual V) : ‖x.val‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using x.property

theorem detected {x : V} (h : ∀ l : UnitDual V, |l.val x| ≤ e) : ‖x‖ ≤ e := by
  obtain ⟨l,b,c⟩ := exists_dual_vector'' ℝ x
  have j : l ∈ closedBall (0 : V →L[ℝ] ℝ) 1 := by simpa using b
  simpa [c] using h ⟨l,j⟩

theorem samples (p : 0 ≤ H) (size : ∀ i x, ‖u i x‖ ≤ H)
    (diff : ∀ i x y, ‖u i x-u i y‖ ≤ H*dist x y) :
    BoundedJets (fun i => scalar (u i)) (2*H) := by
  have h (x : UnitDual V) (v : V) : |x.val v| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs,one_mul] using x.val.le_of_opNorm_le (scalar_norm x) v
  constructor
  · exact fun i x => ((h _ _).trans (size i _)).trans (by linarith)
  intro i x y
  have k : scalar (u i) x - scalar (u i) y =
      x.2.val (u i x.1-u i y.1) + (x.2.val-y.2.val) (u i y.1) := by
    simp only [scalar,sub_apply,map_sub]
    ring
  rw [k]
  refine (abs_add_le _ _).trans ((add_le_add
    ((h _ _).trans (diff i _ _))
    ((Real.norm_eq_abs _).symm.trans_le
      ((x.2.val - y.2.val).le_of_opNorm_le_of_le le_rfl (size i y.1)))).trans ?_)
  have a : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have b : ‖x.2.val-y.2.val‖ ≤ dist x y :=
    (dist_eq_norm_sub _ _).symm.trans_le (le_max_right _ _)
  nlinarith

theorem read_values {f g : D → V} (h : ∀ x, |scalar f x - scalar g x| ≤ e)
    (k : ∀ x y, |(scalar f x-scalar g x) - (scalar f y-scalar g y)| ≤ e*dist x y^α) :
    BoxBound univ α (fun x => f x - g x) e := by
  constructor
  · intro x _
    exact detected fun l => by simpa [scalar] using h (x,l)
  intro x _ y _
  exact detected fun l => by simpa [scalar,Prod.dist_eq] using k (x,l) (y,l)

end Fibre

end Ricci5.Kummer.MovingCap
