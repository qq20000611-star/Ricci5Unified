import Ricci5.KummerAdjointBracket

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

def bracketIso (A : Two) (h : formPf A ≠ 0) : ChartDual ≃ₗ[ℝ] Module.Dual ℝ ChartDual := by
  have inj : Injective (wedgeBracket A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    have z := wedge_slot A x v
    rw [hx,LinearMap.zero_apply] at z
    exact (mul_eq_zero.mp z.symm).resolve_left h
  exact LinearMap.linearEquivOfInjective (wedgeBracket A) inj Subspace.dual_finrank_eq.symm

def symRatio (A B : Two) (h : formPf A ≠ 0) : Module.End ℝ ChartDual :=
  (bracketIso A h).symm.toLinearMap.comp (wedgeBracket B)

theorem symRatio_eval (A B : Two) (h : formPf A ≠ 0) (x y : ChartDual) :
    wedgeBracket A (symRatio A B h x) y = wedgeBracket B x y :=
  DFunLike.congr_fun ((bracketIso A h).apply_symm_apply (wedgeBracket B x)) y

theorem symRatio_right (A B : Two) (h : formPf A ≠ 0) (x y : ChartDual) :
    wedgeBracket A x (symRatio A B h y) = wedgeBracket B x y := by
  rw [wedgeBracket_skew,symRatio_eval,wedgeBracket_skew B,neg_neg]

theorem symRatio_apply (A B : Two) (h : formPf A ≠ 0) (x : ChartDual) (v : C2) :
    symRatio A B h x v = wedgeBracket B x (twoSlot A v) / formPf A := by
  apply (eq_div_iff h).mpr
  rw [mul_comm,←wedge_slot,symRatio_eval]

theorem symRatio_square (A B : Two) (h : formPf A ≠ 0) (x : ChartDual) :
    symRatio A B h (symRatio A B h x) = (formPfCross A B / formPf A) • symRatio A B h x -
      (formPf B / formPf A) • x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have e := wedge_mixed_slot A B (symRatio A B h x) v
  rw [symRatio_eval,wedge_slot,←symRatio_eval A B h (symRatio A B h x),wedge_slot] at e
  field_simp
  linarith
end Ricci5.Kummer.Forms.IndependentMarking
