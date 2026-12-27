import Ricci5.KummerOrbitModeAlgebra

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
variable {B : ChartTriple} {U V : Two}

theorem ratio_mixed_normal (A U V : Two) (p : formPf A ≠ 0)
    (hu : formPfCross A U = 0) (hv : formPfCross A V = 0) :
    let L := slotRatio A U p
    let R := slotRatio A V p
    L * R + R * L = (-formPfCross U V / formPf A) • (1 : Module.End ℝ C2) := by
  intro L R
  apply LinearMap.ext
  intro x
  apply chartDual_ext
  intro ξ
  change ξ (L (R x) + R (L x)) = ξ ((-formPfCross U V / formPf A) • x)
  rw [map_add,map_smul,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff p]
  have a := wedge_mixed_slot A U ξ (R x)
  have b := wedge_mixed_slot A V ξ (L x)
  have c := wedge_mixed_slot U V ξ x
  have d (y) : formPf A * ξ (L y) = wedgeBracket A ξ (twoSlot U y) := by
    rw [←wedge_slot,slotRatio_slot]
  have e (y) : formPf A * ξ (R y) = wedgeBracket A ξ (twoSlot V y) := by
    rw [←wedge_slot,slotRatio_slot]
  rw [slotRatio_slot,hu] at a
  rw [slotRatio_slot,hv] at b
  linarith only [a,b,c,d (R x),e (L x)]

theorem mode_product (h : UnitWedge B) (n : WedgeNormal B U) (m : WedgeNormal B V)
    (j : Fin 3) :
    modeEnd B U j * modeEnd B V j =
      slotRatio (B 0) U h.pos.ne' * slotRatio (B 0) V h.pos.ne' := by
  have sq (k v) : quatField B k (quatField B k v) = -v := by rw [h.quatField_eq,h.quat_sq]
  apply LinearMap.ext
  intro x
  change normalRaise B U (quatField B j (normalRaise B V (quatField B j x))) = _
  rw [normalRaise_comm h m,sq,map_neg]
  have ev (W : Two) (v) : normalRaise B W v = quatField B 0 (slotRatio (B 0) W h.pos.ne' v) := by
    rw [normalRaise,LinearMap.comp_apply,ratioField,dite_eq_left h.pos.ne']
  rw [ev V,normalRaise_comm h n,ev U,sq,neg_neg]
  rfl

theorem mode_trace_same (h : UnitWedge B) (n : WedgeNormal B U) (m : WedgeNormal B V)
    (j : Fin 3) : LinearMap.trace ℝ C2 (modeEnd B U j * modeEnd B V j) =
      -2 * formPfCross U V / formPf (B 0) := by
  have e := congrArg (LinearMap.trace ℝ C2)
    (ratio_mixed_normal (B 0) U V h.pos.ne' (n 0) (m 0))
  rw [map_add,LinearMap.trace_mul_comm ℝ (slotRatio (B 0) V h.pos.ne'),
    map_smul,LinearMap.trace_one,components.finrank_eq,smul_eq_mul] at e
  norm_num at e
  rw [mode_product h n m]
  rw [show -2 * formPfCross U V / formPf (B 0) =
    (-formPfCross U V / formPf (B 0)) * 2 by ring]
  linarith only [e]

theorem quat_distinct_anti (h : UnitWedge B) {j k : Fin 3} (ne : j ≠ k) (v : C2) :
    quatField B j (quatField B k v) = -quatField B k (quatField B j v) := by
  rw [h.quatField_eq]
  have a (x) : h.quat 0 (h.quat 1 x) = -h.quat 1 (h.quat 0 x) := by
    rw [(h.quat_mul _).1,(h.quat_mul _).2,neg_neg]
  have b (x) : h.quat 2 (h.quat 0 x) = -h.quat 0 (h.quat 2 x) := by
    rw [←(h.quat_mul (h.quat 0 x)).1,(h.quat_mul x).2,map_neg]
  have c (x) : h.quat 1 (h.quat 2 x) = -h.quat 2 (h.quat 1 x) := by
    rw [←(h.quat_mul x).1,←(h.quat_mul (h.quat 1 x)).1,←neg_eq_iff_eq_neg.mpr (a (h.quat 1 x))]
  fin_cases j <;> fin_cases k <;> first
    | exact (ne rfl).elim
    | exact a v
    | exact b v
    | exact c v
    | exact neg_eq_iff_eq_neg.mp (a v).symm
    | exact neg_eq_iff_eq_neg.mp (b v).symm
    | exact neg_eq_iff_eq_neg.mp (c v).symm

theorem mode_trace_cross (h : UnitWedge B) (n : WedgeNormal B U) (m : WedgeNormal B V)
    {j k : Fin 3} (ne : j ≠ k) :
    LinearMap.trace ℝ C2 (modeEnd B U j * modeEnd B V k) = 0 := by
  apply trace_of_anti (quatField B k)
  · intro x;rw [h.quatField_eq,h.quat_sq]
  intro x
  let Q := quatField B
  change normalRaise B U (Q j (normalRaise B V (Q k (Q k x)))) =
    -Q k (normalRaise B U (Q j (normalRaise B V (Q k x))))
  unfold Q
  rw [normalRaise_comm h m k (quatField B k x),quat_distinct_anti h ne,map_neg,normalRaise_comm h n]

theorem mode_trace_gram (h : UnitWedge B) (n : WedgeNormal B U) (m : WedgeNormal B V)
    (j k : Fin 3) :
    LinearMap.trace ℝ C2 (modeEnd B U j * modeEnd B V k) =
      (1:Mat) j k * (-2 * formPfCross U V / formPf (B 0)) := by
  by_cases e : j = k
  · subst k; rw [Matrix.one_apply_eq,one_mul,mode_trace_same h n m]
  · rw [Matrix.one_apply_ne e,zero_mul,mode_trace_cross h n m e]

end Ricci5.Kummer.Forms.IndependentMarking
