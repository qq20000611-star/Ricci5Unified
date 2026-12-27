import Ricci5.KummerOrbitSpatialFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


/-- The wedge matrix uses the Pfaffian on its diagonal. -/
def pfGram (B : ChartTriple) : Mat := fun i j => formPfCross (B i) (B j) / 2

def removeSlot (X Y : Two) :=
  Y - (formPfCross Y X / (2 * formPf X)) • X

def orthFrame (B : ChartTriple) : ChartTriple :=
  ![B 0,removeSlot (B 0) (B 1),removeSlot (removeSlot (B 0) (B 1)) (removeSlot (B 0) (B 2))]

def DefiniteFrame (B : ChartTriple) : Prop :=
  ∀ i, 0 < formPf (orthFrame B i)

theorem cross_remove (X Y Z : Two) :
    formPfCross (removeSlot X Y) Z =
      formPfCross Y Z - formPfCross Y X / (2 * formPf X) * formPfCross X Z := by
  rw [removeSlot,←crossFunctional_apply,map_sub,map_smul,smul_eq_mul,
    crossFunctional_apply,crossFunctional_apply]

theorem remove_perp {X : Two} (p : 0 < formPf X) (Y : Two) :
    formPfCross (removeSlot X Y) X = 0 := by
  rw [cross_remove,cross_diagonal,div_mul_cancel₀ _ (by positivity),sub_self]

theorem DefiniteFrame.orth {B : ChartTriple} (h : DefiniteFrame B) (i j : Fin 3) (e : i ≠ j) :
    formPfCross (orthFrame B i) (orthFrame B j) = 0 := by
  have a : 0 < formPf (B 0) := h 0
  have b : 0 < formPf (removeSlot (B 0) (B 1)) := h 1
  have p : formPfCross (orthFrame B 1) (orthFrame B 0) = 0 := remove_perp a _
  have q : formPfCross (orthFrame B 2) (orthFrame B 1) = 0 := remove_perp b _
  have r : formPfCross (orthFrame B 2) (orthFrame B 0) = 0 := by
    change formPfCross (removeSlot _ _) (B 0) = 0
    rw [cross_remove,remove_perp a,remove_perp a,mul_zero,sub_zero]
  fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim | exact p | exact q | exact r | (rw [cross_commute]; first | exact p | exact q | exact r)

theorem UnitWedge.orthFrame_eq {B : ChartTriple} (h : UnitWedge B) : orthFrame B = B := by
  have k (i j : Fin 3) (e : j ≠ i) : removeSlot (B i) (B j) = B j := by
    rw [removeSlot,h.orth j i e,zero_div,zero_smul,sub_zero]
  funext i
  fin_cases i
  · rfl
  · exact k 0 1 (by decide)
  · change removeSlot (removeSlot (B 0) (B 1)) (removeSlot (B 0) (B 2)) = B 2
    rw [k 0 1 (by decide),k 0 2 (by decide),k 1 2 (by decide)]

theorem UnitWedge.definite {B : ChartTriple} (h : UnitWedge B) : DefiniteFrame B := by
  intro i
  rw [h.orthFrame_eq,h.equal i]
  exact h.pos

theorem pfGram_diag (B : ChartTriple) (i : Fin 3) : pfGram B i i = formPf (B i) := by
  change formPfCross _ _ / 2 = _
  rw [cross_diagonal]
  ring


def mixedGram (B C : ChartTriple) : Mat := fun i j => formPfCross (B i) (C j) / 2

theorem mixedGram_swap (B C : ChartTriple) : mixedGram B C = (mixedGram C B)ᵀ := by
  ext i j
  exact congrArg (· / 2) (cross_commute _ _)

theorem mixedGram_orth (B C : ChartTriple) :
    (mixedGram (orthFrame B) C).det = (mixedGram B C).det := by
  simp only [det_fin_three,mixedGram,orthFrame,cons_val_zero,cons_val_one,cons_val_two,
    head_cons,tail_cons,cross_remove]
  ring

theorem pfGram_det (B : ChartTriple) : (pfGram (orthFrame B)).det = (pfGram B).det := by
  change (mixedGram (orthFrame B) (orthFrame B)).det = (mixedGram B B).det
  rw [mixedGram_orth,mixedGram_swap B (orthFrame B),det_transpose,mixedGram_orth]

theorem DefiniteFrame.det_eq {B : ChartTriple} (h : DefiniteFrame B) :
    (pfGram B).det = ∏ i, formPf (orthFrame B i) := by
  have eq : pfGram (orthFrame B) = diagonal (fun i => formPf (orthFrame B i)) := by
    ext i j
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq,pfGram_diag]
    rw [diagonal_apply_ne _ e]
    exact div_eq_zero_iff.mpr (Or.inl (h.orth i j e))
  rw [←pfGram_det B,eq,det_diagonal]

theorem DefiniteFrame.det_pos {B : ChartTriple} (h : DefiniteFrame B) : 0 < (pfGram B).det := by
  rw [h.det_eq]
  exact Finset.prod_pos fun i _ => h i

end Ricci5.Kummer.Forms.IndependentMarking
