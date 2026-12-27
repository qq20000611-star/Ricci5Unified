import Ricci5.KummerA1Box

/-! # Weighted scalar bounds and differences on backward boxes -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



def AtScale (D : Set Y) (q : ℝ) (F : Scalar) :=
  ∃ C, 0 < C ∧ ∀ z, Good D z → Bdd (back z) F (C * rad z ^ q)

def AH (D : Set Y) (a q : ℝ) (F : Scalar) :=
  ∃ C, 0 < C ∧ ∀ z, Good D z → Osc (back z) F a (C * rad z ^ (q-a))

def AT (D : Set Y) (a q : ℝ) (F : Scalar) :=
  ∃ C, 0 < C ∧ ∀ z, Good D z → Tick (back z) F (1+a) (C * rad z ^ (q-1-a))

structure Loc0 (D : Set Y) (a q : ℝ) (F : Scalar) : Prop where
  b : AtScale D q F
  osc : AH D a q F

structure Loc1 (D : Set Y) (a q : ℝ) (F : Scalar) : Prop where
  smooth : Smooth D F
  b : AtScale D q F
  dx : ∀ i, Loc0 D a (q-1) (X i F)
  tick : AT D a q F

theorem Good.weaken (g : Good D z) (e : q ≤ p) (l : 0 ≤ c) :
    c * rad z^p ≤ c * rad z^q :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge g.pos g.small e) l

theorem Good.nonpos (g : Good D z) (e : q ≤ 0) (l : 0 ≤ c) : c ≤ c * rad z^q := by
  simpa only [Real.rpow_zero,mul_one] using g.weaken e l

theorem B.scale (h : B D F) (e : q ≤ 0) : AtScale D q F := by
  obtain ⟨C,c,b⟩ := h
  exact ⟨C,c,fun _ g => (b.restrict g.inside).mono (g.nonpos e c.le)⟩

theorem H.scale (h : H D a F) (e : q ≤ a) : AH D a q F := by
  obtain ⟨C,c,b⟩ := h
  exact ⟨C,c,fun _ g => (b.restrict g.inside).mono (g.nonpos (sub_nonpos.mpr e) c.le)⟩

theorem Kt.scale (h : Kt D a F) (e : q ≤ 1+a) : AT D a q F := by
  obtain ⟨C,c,b⟩ := h
  exact ⟨C,c,fun _ g => (b.restrict g.inside).mono (g.nonpos (by linarith) c.le)⟩

theorem C0.scale (h : C0 D a F) (p : Fraction a) (e : q ≤ 0) : Loc0 D a q F :=
  ⟨h.b.scale e,h.h.scale (e.trans p.pos.le)⟩

theorem Reg.scale (h : Reg D a (k+1) F) (p : Fraction a) : Loc1 D a 0 F :=
  ⟨h.smooth,h.b.scale le_rfl,fun i => (h.dx i).c.scale p (by norm_num),
    (h.tick (by omega)).scale (by linarith [p.pos])⟩

end Ricci5.Kummer.AxisChart
