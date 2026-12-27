import Ricci5.KummerHodgeForcingLinear
import Ricci5.KummerGlobalVolume
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual dual Kähler energy on the fixed resolution. Polarization
makes the coordinate-independent pairing continuous, even though the
adapted frame selected pointwise need not be a continuous frame. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Concentration

private def data (i : ChartIndex) (p w : C2) : C2 :=
  match i with
  | .window _ => w
  | .cap _ _ => HodgeOverlap.toCoframe p w

private def weights (P : BackgroundScale) (i : ChartIndex) (p : C2) : ℝ × ℝ :=
  match i with
  | .window _ => (1,1)
  | .cap _ _ => ((capQ P.a P.S p/(CapMetric.weight p.1)^2)⁻¹,(capD P.a P.S p/(4*capQ P.a P.S p))⁻¹)

private def coordinatePair (P : BackgroundScale) (i : ChartIndex) (p w v : C2) : ℝ :=
  (weights P i p).1*⟪(data i p w).1,(data i p v).1⟫_ℝ+
    (weights P i p).2*⟪(data i p w).2,(data i p v).2⟫_ℝ

private theorem data_add (i : ChartIndex) (p w v : C2) : data i p (w+v)=data i p w+data i p v := by
  cases i
  · rfl
  · apply Prod.ext <;> simp [data,HodgeOverlap.toCoframe,add_div]; ring

private theorem data_smul (i : ChartIndex) (p w : C2) (c : ℝ) : data i p (c • w)=c • data i p w := by
  cases i
  · rfl
  · apply Prod.ext <;> simp [data,HodgeOverlap.toCoframe,Complex.real_smul] <;> ring

private theorem coordinate_self (P : BackgroundScale) (i : ChartIndex) (p w : C2) :
    coordinatePair P i p w w=chartDual P i p w := by
  cases i <;> simp [coordinatePair,data,weights,chartDual,capDual,FibreWeight.diagonal,flatNorm,
    real_inner_self_eq_norm_sq,Complex.sq_norm]

def pointPair (P : BackgroundScale) (u v : smoothFields) (y : Resolved) : ℝ :=
  let F := P.frame y
  coordinatePair P F.index F.parameter (chartCoeffs F (u.val y)) (chartCoeffs F (v.val y))

theorem point_self (P : BackgroundScale) (u : smoothFields) (y : Resolved) :
    pointPair P u u y=dualSquare P y (u.val y) := coordinate_self _ _ _ _

theorem point_symm (P : BackgroundScale) (u v : smoothFields) (y : Resolved) :
    pointPair P u v y=pointPair P v u y := by
  simp only [pointPair,coordinatePair,real_inner_comm (x:=(data _ _ (chartCoeffs _ (u.val y))).1)
      (y:=(data _ _ (chartCoeffs _ (v.val y))).1),
    real_inner_comm (x:=(data _ _ (chartCoeffs _ (u.val y))).2)
      (y:=(data _ _ (chartCoeffs _ (v.val y))).2)]

private theorem coeff_add (F : SurfaceFrame y) (u v : smoothFields) :
    chartCoeffs F ((u+v).val y)=chartCoeffs F (u.val y)+chartCoeffs F (v.val y) := rfl

private theorem coeff_smul (F : SurfaceFrame y) (u : smoothFields) (c : ℝ) :
    chartCoeffs F ((c • u).val y)=c • chartCoeffs F (u.val y) := rfl

theorem point_add (P : BackgroundScale) (u v w : smoothFields) (y : Resolved) :
    pointPair P (u+v) w y=pointPair P u w y+pointPair P v w y := by
  simp only [pointPair,coeff_add,coordinatePair,data_add,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem point_smul (P : BackgroundScale) (c : ℝ) (u v : smoothFields) (y : Resolved) :
    pointPair P (c • u) v y=c*pointPair P u v y := by
  simp only [pointPair,coeff_smul,coordinatePair,data_smul,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left]
  ring

theorem pairing_continuous (P : BackgroundScale) (u v : smoothFields) :
    Continuous (pointPair P u v) := by
  have eqn : pointPair P u v=fun y => (dualSquare P y ((u+v).val y)-
      dualSquare P y (u.val y)-dualSquare P y (v.val y))/2 := by
    funext y
    simp only [←point_self,point_add,point_symm P u (u+v),point_symm P v (u+v),point_add,point_symm P v u]
    ring
  rw [eqn]
  exact (((dual_section_continuous P (u+v).property.continuous).sub
    (dual_section_continuous P u.property.continuous)).sub
    (dual_section_continuous P v.property.continuous)).div_const _

theorem dual_zero (P : BackgroundScale) (u : smoothFields) (y : Resolved)
    (zero : dualSquare P y (u.val y)=0) : u.val y=0 := by
  have h := (dual_test P y (u.val y) (M:=0) le_rfl).mp zero.le
  ext v
  have s := h v
  rw [zero_mul] at s
  exact Complex.normSq_eq_zero.mp (le_antisymm s (Complex.normSq_nonneg _))

end Ricci5.Kummer.Variational
