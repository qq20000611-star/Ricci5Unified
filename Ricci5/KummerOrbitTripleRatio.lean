import Ricci5.KummerOrbitLimitTriple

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem chartDual_ext {v w : C2} (h : ∀ x : ChartDual, x v = x w) : v = w := by
  apply Prod.ext
  · exact Complex.ext (h (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))
      (h (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))
  · exact Complex.ext (h (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))
      (h (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))

def slotIso (A : Two) (h : formPf A ≠ 0) : C2 ≃ₗ[ℝ] ChartDual := by
  let e : ChartDual ≃ₗ[ℝ] Module.Dual ℝ C2 := {
    toFun := fun v => v.toLinearMap
    invFun := fun v => v.toContinuousLinearMap
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine LinearMap.linearEquivOfInjective (twoSlot A) ?_ ?_
  · intro v w eq
    apply chartDual_ext
    intro x
    apply mul_left_cancel₀ h
    rw [←wedge_slot,←wedge_slot,eq]
  · rw [e.finrank_eq,Subspace.dual_finrank_eq]

def slotRatio (A B : Two) (h : formPf A ≠ 0) : C2 →ₗ[ℝ] C2 :=
  (slotIso A h).symm.toLinearMap.comp (twoSlot B)

theorem slotRatio_slot (A B : Two) (h : formPf A ≠ 0) (x : C2) :
    twoSlot A (slotRatio A B h x) = twoSlot B x :=
  (slotIso A h).apply_symm_apply _

theorem slot_skew (A : Two) (x y : C2) : twoSlot A x y = -twoSlot A y x :=
  twoEvaluation_skew _ _ _

theorem slotRatio_adj (A B : Two) (h : formPf A ≠ 0) (x y : C2) :
    twoSlot A (slotRatio A B h x) y = twoSlot A x (slotRatio A B h y) := by
  rw [slot_skew A x,slotRatio_slot,slotRatio_slot,slot_skew B x]

theorem slotRatio_sq (A B : Two) (h : formPf A ≠ 0)
    (eq : formPf B = formPf A) (orth : formPfCross A B = 0) (x : C2) :
    slotRatio A B h (slotRatio A B h x) = -x := by
  apply chartDual_ext
  intro ξ
  apply mul_left_cancel₀ h
  have e := wedge_mixed_slot A B ξ (slotRatio A B h x)
  rw [slotRatio_slot,wedge_slot,eq,orth] at e
  rw [←wedge_slot,slotRatio_slot,map_neg]
  linarith

theorem slotRatio_anti (A B C : Two) (h : formPf A ≠ 0)
    (ab : formPfCross A B = 0) (ac : formPfCross A C = 0)
    (bc : formPfCross B C = 0) (x : C2) :
    slotRatio A B h (slotRatio A C h x) = -slotRatio A C h (slotRatio A B h x) := by
  apply chartDual_ext
  intro ξ
  apply mul_left_cancel₀ h
  have e := wedge_mixed_slot A B ξ (slotRatio A C h x)
  have f := wedge_mixed_slot A C ξ (slotRatio A B h x)
  have g := wedge_mixed_slot B C ξ x
  rw [slotRatio_slot,ab] at e
  rw [slotRatio_slot,ac] at f
  rw [bc] at g
  rw [←wedge_slot,←wedge_slot,map_neg,map_neg,slotRatio_slot,slotRatio_slot]
  linarith

structure UnitWedge (B : ChartTriple) : Prop where
  pos : 0 < formPf (B 0)
  equal : ∀ i, formPf (B i) = formPf (B 0)
  orth : ∀ i j, i ≠ j → formPfCross (B i) (B j) = 0

theorem unitWedge_of_gram {B : ChartTriple} (i : ChartIndex)
    (g : ∀ j k, formPfCross (B j) (B k) / (2 * Complex.normSq i.areaCoefficient) =
      (1:Mat) j k) : UnitWedge B := by
  have e j k := (div_eq_iff (area_nonzero i)).mp (g j k)
  have d j : formPf (B j) = Complex.normSq i.areaCoefficient := by
    have r := e j j
    rw [cross_diagonal,Matrix.one_apply_eq] at r
    linarith
  refine ⟨?_,fun j => (d j).trans (d 0).symm,?_⟩
  · rw [d]
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) (right_ne_zero_of_mul (area_nonzero i)).symm
  · intro j k h
    rw [e,Matrix.one_apply_ne h,zero_mul]

theorem UnitWedge.plane {B : ChartTriple} (h : UnitWedge B) (v : Period) (hv : v ≠ 0) :
    0 < formPf (tripleMap B v) := by
  have eq (i j) : 2 * formPfCross (B j) (B i) = ((4 * formPf (B 0)) • (1:Mat)) i j := by
    by_cases e : j = i
    · subst j
      simp [cross_diagonal,h.equal i]; ring
    · simp [h.orth j i e,Matrix.one_apply_ne (Ne.symm e)]
  have a := frame_quadratic eq v
  rw [smul_mulVec,one_mulVec,smul_dotProduct,smul_eq_mul] at a
  have p : 0 < v ⬝ᵥ v := by simpa using (dotProduct_self_star_pos_iff.mpr hv)
  linarith [mul_pos h.pos p]

def wedgeMetric (B : ChartTriple) (x y : C2) : ℝ :=
  wedgeBracket (B 0) (twoSlot (B 1) x) (twoSlot (B 2) y) / formPf (B 0)

theorem UnitWedge.nonzero {B : ChartTriple} (h : UnitWedge B) {x : C2} (hx : x ≠ 0) :
    wedgeMetric B x x ≠ 0 := by
  intro e
  let u := twoSlot (B 1) x
  let v := twoSlot (B 2) x
  have z (i : Fin 3) : wedgeBracket (B i) u v = 0 := by
    fin_cases i
    · exact (div_eq_zero_iff.mp e).resolve_right h.pos.ne'
    · change wedgeBracket (B 1) (twoSlot (B 1) x) v = 0
      rw [wedgeBracket_skew,wedge_slot,show v x = 0 from twoEvaluation_self _ _,mul_zero,neg_zero]
    · change wedgeBracket (B 2) u (twoSlot (B 2) x) = 0
      rw [wedge_slot,show u x = 0 from twoEvaluation_self _ _,mul_zero]
  have two : simpleTwo u v = 0 := by
    by_contra ne
    have o i : formPfCross (simpleTwo u v) (B i) = 0 := z i
    have neg := negative_complement (tripleMap B) h.plane
      (B:=simpleTwo u v) (fun w => by simp [cross_linear,o]) ne
    rw [simpleTwo_null] at neg
    exact lt_irrefl _ neg
  have p : formPf (B 2) ≠ 0 := (h.equal 2).trans_ne h.pos.ne'
  obtain ⟨w,hw⟩ : ∃ w, v w ≠ 0 := by
    by_contra! no
    apply hx
    apply (slotIso (B 2) p).injective
    rw [map_zero]
    exact ContinuousLinearMap.ext no
  let c := u w / v w
  have tx : u = c • v := by
    apply ContinuousLinearMap.ext
    intro y
    have ev := DFunLike.congr_fun two ![w,y]
    rw [simpleTwo_eval] at ev
    change u w * v y - u y * v w = 0 at ev
    change u y = u w / v w * v y
    field_simp; linarith
  let T := slotRatio (B 2) (B 1) p
  have a : T x = c • x := by
    apply (slotIso (B 2) p).injective
    change twoSlot (B 2) (slotRatio (B 2) (B 1) p x) = twoSlot (B 2) (c • x)
    rw [slotRatio_slot,map_smul]
    exact tx
  have b : T (T x) = -x := slotRatio_sq _ _ p ((h.equal 1).trans (h.equal 2).symm)
    (h.orth 2 1 (by decide)) x
  rw [a,map_smul,a,smul_smul] at b
  have f : (c*c+1) • x = 0 := by rw [add_smul,one_smul,b,neg_add_cancel]
  exact (show c*c+1 ≠ 0 by nlinarith) ((smul_eq_zero.mp f).resolve_right hx)

end Ricci5.Kummer.Forms.IndependentMarking
