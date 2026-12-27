import Ricci5.KummerA1Reciprocal

/-! # Positive square roots with a fixed ellipticity margin -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


def root (F : Scalar) : Scalar := fun z => Real.sqrt (F z)

theorem Smooth.sqrt (f : Smooth D F) (h : Positive D F) : Smooth D (root F) :=
  fun _ j => (f _ j).sqrt (h.pos j).ne'

theorem Positive.sqrt (h : Positive D F) : Positive D (root F) := by
  obtain ⟨m,j,p⟩ := h
  exact ⟨√m,Real.sqrt_pos.mpr j,fun z x => Real.sqrt_le_sqrt (p z x)⟩

theorem Positive.twice (h : Positive D F) : Positive D ((fun _ => 2) * F) := by
  obtain ⟨m,j,p⟩ := h
  exact ⟨2*m,by positivity,fun z x => mul_le_mul_of_nonneg_left (p z x) zero_le_two⟩

theorem B.sqrt (h : B D F) : B D (root F) := by
  obtain ⟨C,c,b⟩ := h
  refine ⟨√C,by positivity,fun z j => ?_⟩
  rw [root,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (b _ j))

theorem Positive.dom (h : Positive D F) : Dom D (root F) F := by
  obtain ⟨m,p,u⟩ := h.sqrt
  refine ⟨m⁻¹,by positivity,fun x q y j => ?_⟩
  rw [le_inv_mul_iff₀ p]
  have d : m ≤ root F y + root F x := by linarith [u x q,u y j]
  apply (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans_eq
  rw [←abs_of_pos (p.trans_le d),←abs_mul,←sq_sub_sq,root,root,
    Real.sq_sqrt (h.pos j).le,Real.sq_sqrt (h.pos q).le]

theorem Smooth.proot (f : Smooth D F) (h : Positive D F) (i : Dir) :
    EqOn (pd i (root F)) (pd i F / ((fun _ => 2)* root F)) D := by
  intro z j
  apply (f.sqrt h).read i j
  have l := (f.along i j).sqrt (show F (line z (dir i) 0) ≠ 0 by rw [line_zero]; exact h.away.ne j)
  rw [line_zero] at l
  exact l

theorem Reg.sqrt [OpenD D] (f : Reg D a k F) (h : Positive D F) : Reg D a k (root F) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply reg_of_order (f.smooth.sqrt h) ⟨f.b.sqrt,h.dom.h f.h⟩
      (fun p => h.dom.tick (f.tick p))
    intro i n j
    have l := ih n (by have := cost_one i; omega) (f.lower (n:=n) (by omega))
    exact ((f.partial i j).div ((Reg.const D a n 2).mul l) h.sqrt.twice.away).congr
      (f.smooth.proot h i).symm

end Ricci5.Kummer.AxisChart
