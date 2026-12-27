import Ricci5.KummerRenderOperator

/-! # Positive definiteness of the principal matrix follows from the physical metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame V Ix} {u : Y → Data V W} {F : Field} {b : Sharp V}

omit [FiniteDimensional ℝ V] in
theorem positive {g : Jet V} (f : IsBasis a) (m : g.Metric b) :
    AtlasHeat.Positive (Bochner.mat (co a b)) := by
  refine ⟨co_symm m a,fun p h => ?_⟩
  have k : b (dualize a p) ≠ 0 := by
    intro e
    have z := m.right (dualize a p)
    rw [e,map_zero] at z
    apply h
    ext i
    have r := congrArg (fun l : Dual V => l (a.e i)) z
    simpa [dualize,f _ _] using r.symm
  rw [Bochner.form_axis,form_co,raised]
  exact (show 0 < g.val (b (dualize a p)) (b (dualize a p)) from m.positive _ k).trans_eq
    (by rw [m.right])

omit [FiniteDimensional ℝ V] in
theorem elliptic {g : Jet V} (f : IsBasis a) (m : g.Metric b)
    (s : symbol Q z = co a b) : Upgrade.pos Q z := by
  change AtlasHeat.Positive (Bochner.mat (symbol Q z))
  rw [s]
  exact positive f m

end Ricci5.Render
