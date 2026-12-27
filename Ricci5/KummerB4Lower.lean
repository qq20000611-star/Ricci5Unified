import Ricci5.KummerB4Ricci

/-! # Fully covariant curvature and Ricci symmetries -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable {g : Jet V} {b : Sharp V}
namespace Jet.Metric
variable (m : g.Metric b)
include m

theorem lowerR (x y z u : V) :
    g.val (riem g b y z x) u =
    (g.dd x z y u - g.dd x u y z - g.dd y z x u + g.dd y u x z) / 2 -
      g.val (christ b g.d x u) (christ b g.d y z) +
      g.val (christ b g.d y u) (christ b g.d x z) := by
  simp only [riem,curve_apply,map_add,map_sub,add_apply,sub_apply]
  rw [m.lowerD,m.lowerD,m.commute x y,
    m.compatible x (christ b g.d y z),m.compatible y (christ b g.d x z)]
  ring

theorem skew₂ (x y z u : V) :
    g.val (riem g b y z x) u = -g.val (riem g b y u x) z := by
  rw [m.lowerR,m.lowerR,m.base (christ b g.d y z),m.base (christ b g.d x z)]
  ring

theorem pair (x y z u : V) :
    g.val (riem g b y z x) u = g.val (riem g b u x z) y := by
  simp only [m.lowerR,m.commute,m.second,m.symmetry,m.base]
  ring

theorem tr_term (l : Dual V) (x y z : V) :
    l (riem g b y z x) = g.val (riem g b y z x) (b l) := by
  rw [m.base,m.right]

end Jet.Metric

theorem skew₁ (g : Jet V) (b : Sharp V) (x y z : V) :
    riem g b y z x = -riem g b x z y := by
  simp only [riem,curve_apply]; abel

omit [FiniteDimensional ℝ V] in
theorem Frame.flip_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Frame V ι) (m : g.Metric b) (A : Bi V E) :
    ∑ i, A (b (a.l i)) (a.e i) = a.trace b A := by
  let a' : Frame V ι :=
    ⟨fun i => b (a.l i),fun i => g.val (a.e i), fun x => by
      simp only [m.base _ x,←map_smul,←map_sum,expand_dual,m.left]⟩
  simpa only [Frame.trace,a',m.left] using a'.independent a b A

theorem Jet.Metric.ricci_sym (m : g.Metric b) (a : Frame V ι) (x y : V) :
    ricci a g b x y = ricci a g b y x := by
  let A : Form V := slot2 z u => g.val (riem g b y x z) u
  have eq (z u : V) : g.val (riem g b x y z) u = A u z := by
    rw [m.pair,skew₁,map_neg,neg_apply,m.skew₂ u y z x,neg_neg]; rfl
  simp only [ricci,Frame.tr,m.tr_term]
  simp_rw [eq]
  exact a.flip_trace m A

end Ricci5.Kummer.Residual
