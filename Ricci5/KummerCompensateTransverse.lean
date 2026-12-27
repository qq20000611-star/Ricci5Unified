import Ricci5.KummerCompensateShift

/-! # Transverse derivatives when the phase depends on one space variable -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Compensate

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {I : Type*} [Fintype I] {A ξ : I → Field}

def Still (i : Ix) (F : Field) := ∀ s y, F (slide i s y) = F y

namespace Still
variable (b : Still i F)
include b

theorem rate_eq (T : ℝ) (s : ℝ) (y : Y) :
    rate T F (slide i s y) = rate T F y := by
  have w : (fun t => F (t,y.2+s • e i)) = fun t => F (t,y.2) := funext fun t => b s (t,y.2)
  simp only [rate,slide,w]

theorem space (j : Ix) : Still i (ds j F) := by
  intro s y
  have w : (fun x => slice F y.1 (x+s • e i)) = slice F y.1 := funext fun x => b s (y.1,x)
  simp only [ds,slide,←fderiv_comp_add_right,w]

theorem direction (a : ∀ l j, SpatialAt (q.A l j) z) :
    Direction i (q.principal T F) (-variation q i F) z := by
  have d (j l) : HasDerivAt (fun r => q.A j l (slide i r z) * ds j (ds l F) z)
      (ds i (q.A j l) z * ds j (ds l F) z) 0 :=
    (show HasDerivAt _ _ _ from spatial_direction (a j l) i).mul_const _
  have w := (hasDerivAt_const (0:ℝ) (rate T F z)).fun_sub
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
      HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ => d j l)))
  have u (j l : Ix) (s : ℝ) : ds j (ds l F) (slide i s z) = ds j (ds l F) z :=
    (b.space l).space j s z
  simpa only [Direction,Coeff.principal,b.rate_eq,u,
    zero_sub,Pi.neg_apply,variation] using! w

end Still

def transSource (T : ℝ) (q : Coeff J) (i : Ix) (A ξ : I → Field) (G : Field) : Field :=
  fun y => ds i G y - ∑ d, (ds i (A d) y * q.principal T (ξ d) y +
    A d y * (-variation q i (ξ d) y))

def adjusted (T : ℝ) (q : Coeff J) (A ξ : I → Field) (G : Field) : Field :=
  fun y => G y - ∑ d, A d y * q.principal T (ξ d) y

theorem trans_direction (c : ∀ d, Still i (ξ d)) (a : ∀ l j, SpatialAt (q.A l j) z)
    (b : ∀ d, SpatialAt (A d) z) (u : SpatialAt G z) :
    Direction i (adjusted T q A ξ G) (transSource T q i A ξ G) z := by
  have w d := (show HasDerivAt _ _ _ from spatial_direction (b d) i).fun_mul
    (show HasDerivAt _ _ _ from (c d).direction (T:=T) a)
  simpa only [slide_zero,Pi.neg_apply] using!
    (show HasDerivAt _ _ _ from spatial_direction u i).fun_sub
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun d _ => w d))

end Ricci5.Compensate
