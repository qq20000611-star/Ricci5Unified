import Ricci5.KummerB4Cancellation

/-! # The Lichnerowicz operator with the nonpositive rough-Laplacian convention -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (a : Frame V ι) (g : Jet V) (b : Sharp V) (h : Jet V)

def rough (x y : V) :=
  ∑ i, hess (christ b g.d) (dc b g) h (a.e i) (b (a.l i)) x y

def rmAct (x y : V) :=
  ∑ i, h.val (riem g b x y (a.e i)) (b (a.l i))

def lich (x y : V) :=
  rough a g b h x y + rmAct a g b h x y + rmAct a g b h y x -
  ricci a g b x (b (h.val y)) - ricci a g b y (b (h.val x))

variable {g b h}
theorem ricci_contraction (m : g.Metric b) (h : Jet V) (x y : V) :
    (∑ i, h.val y (riem g b x (b (a.l i)) (a.e i))) =
    -ricci a g b x (b (h.val y)) := by
  simp only [ricci,Frame.tr,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [m.tr_term,m.skew₂,m.tr_term (a.l i)]

theorem principal_eq (m : g.Metric b) (s : h.Sym) (x y : V) :
    principal a (hess (christ b g.d) (dc b g) h) b x y = -lich a g b h x y := by
  rw [cancellation _ _ _ m _ (s.hess_sym _ _)]
  simp only [commuted,s.ricci_identity _ _ m.symmetry,←show riem g b =
    curve (christ b g.d) (dc b g) from rfl,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,ricci_contraction a m,lich,rmAct,rough]
  ring

theorem flat_lich (e : ∀ x y, ricci a g b x y = 0) (h : Jet V) (x y : V) :
    lich a g b h x y = rough a g b h x y + rmAct a g b h x y + rmAct a g b h y x := by
  simp [lich,e]

end Ricci5.Kummer.Residual
