import Ricci5.KummerA1ParallelJet

/-! # Pullback on a smaller cylinder with a uniform spatial image bound -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


structure Chart (S T R L a : ℝ) (G : MF Ix) (Z : Scalar) (A : MF N) (φ : Position) : Prop
    extends Seed S T R L a G Z A φ where
  maps : MapsTo (lift φ) (cyl S T L) (cyl S T R)

theorem Chart.restrict (h : Chart S T R L a G Z A φ) (v : r ≤ L) :
    Chart S T R r a G Z A φ :=
  ⟨h.toSeed.restrict v,fun _ e => h.maps (smaller le_rfl v e)⟩

theorem Seed.chart (h : Seed S T R L a G Z A φ) (v : 0 < R) (l : 0 < L) :
    ∃ r, 0 < r ∧ r ≤ L ∧ Chart S T R r a G Z A φ := by
  obtain ⟨C,c,b⟩ := speed (cyl_convex _ _ _) (φ:=φ)
    (fun i => (h.jet.regular i).lower (by decide : 2 ≤ 3))
  let r := min L (R/C)
  have t : r ≤ L := min_le_left _ _
  have q : r ≤ R/C := min_le_right _ _
  refine ⟨r,by unfold r; positivity,t,h.restrict t,fun z e => cyl_in e.1 ?_⟩
  have d := smaller (S:=S) le_rfl t e
  have f := b (center z) (center_in d) z d
  rw [h.origin d,sub_zero] at f
  have j := (lt_div_iff₀ c).mp ((cyl_norm e).trans_le q)
  simp only [center,pin,axis_zero,sub_zero,sub_self,abs_zero,add_zero] at f
  exact f.trans_lt (by rwa [mul_comm])

theorem Chart.subst (h : Chart S T R L a G Z A φ) :
    Subst (cyl S T L) (cyl S T R) a 3 φ := ⟨h.maps,h.jet.regular⟩

theorem Chart.metric_reg (h : Chart S T R L a G Z A φ) (p : Fraction a) :
    RM (cyl S T L) a 2 (pulled G φ) := by
  have r : RM (cyl S T L) a 2 (substitute G φ) := fun i j =>
    ((h.axes.ambient.reg i j).compThree p h.subst).lower (by decide)
  exact (h.jet.jac_reg.tr.mul r).mul h.jet.jac_reg

theorem Chart.metric_sym (h : Chart S T R L a G Z A φ) : Sym (cyl S T L) (pulled G φ) := by
  intro z e i j
  rw [pulled_eq,pulled_eq,h.axes.ambient.sym.pair (h.maps e)]

end Ricci5.Kummer.AxisChart
