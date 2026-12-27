import Ricci5.KummerUniformPairedEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

abbrev ChartDual := C2 →L[ℝ] ℝ

def wedgeBracket (A : Two) : ChartDual →ₗ[ℝ] ChartDual →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => formPfCross (simpleTwo x y) A)
    (by intros; simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        simpleTwo_eval,ContinuousLinearMap.add_apply]; ring)
    (by intros; simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        simpleTwo_eval,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring)
    (by intros; simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        simpleTwo_eval,ContinuousLinearMap.add_apply]; ring)
    (by intros; simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        simpleTwo_eval,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring)

theorem wedgeBracket_eval (A : Two) (x y : ChartDual) :
    wedgeBracket A x y = formPfCross (simpleTwo x y) A := rfl

theorem wedgeBracket_skew (A : Two) (x y : ChartDual) :
    wedgeBracket A x y = -wedgeBracket A y x := by
  simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,simpleTwo_eval]
  ring

theorem wedgeBracket_self (A : Two) (x : ChartDual) : wedgeBracket A x x = 0 := by
  linarith [wedgeBracket_skew A x x]

def twoSlot (A : Two) : C2 →ₗ[ℝ] ChartDual where
  toFun v := (twoEvaluation A v).toContinuousLinearMap
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

theorem wedge_slot (A : Two) (x : ChartDual) (v : C2) :
    wedgeBracket A x (twoSlot A v) = formPf A * x v := by
  have eq : (wedgeBracket A x).comp (twoSlot A) = formPf A • x.toLinearMap := by
    apply tangentBasis.ext
    intro k
    rw [tangentBasis_val,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul,
      ContinuousLinearMap.coe_coe,wedgeBracket_eval]
    have s (u w : C2) : twoSlot A u w = A ![u,w] := rfl
    have zero (u : C2) : A ![u,u] = 0 := twoEvaluation_self A u
    have sk (u w : C2) : A ![u,w] = -A ![w,u] := twoEvaluation_skew A u w
    change formPfCross (simpleTwo x (twoSlot A (oriented k))) A = _ * x (oriented k)
    fin_cases k <;> simp only [Fin.reduceFinMk,formPfCross,formPf,pf,
      ContinuousAlternatingMap.add_apply,simpleTwo_eval,s,zero,
      sk (oriented 1) (oriented 0),sk (oriented 2) (oriented 0),sk (oriented 3) (oriented 0),
      sk (oriented 2) (oriented 1),sk (oriented 3) (oriented 1),sk (oriented 3) (oriented 2)] <;> ring
  exact DFunLike.congr_fun eq v

theorem wedge_mixed_slot (A B : Two) (x : ChartDual) (v : C2) :
    wedgeBracket A x (twoSlot B v) + wedgeBracket B x (twoSlot A v) = formPfCross A B * x v := by
  have h := wedge_slot (A+B) x v
  have add (y) : wedgeBracket (A+B) x y = wedgeBracket A x y + wedgeBracket B x y := by
    simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
    ring
  have eq : twoSlot (A+B) v = twoSlot A v + twoSlot B v := by
    apply ContinuousLinearMap.ext; intro w; rfl
  rw [eq,add,map_add,map_add,wedge_slot,wedge_slot] at h
  unfold formPfCross
  linarith
end Ricci5.Kummer.Forms.IndependentMarking
