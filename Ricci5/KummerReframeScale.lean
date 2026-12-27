import Ricci5.KummerReframeLift

/-! # Encoding and chart switch commute with normalized dilation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reframe

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix
open CapScale (dilate)
open BaseMetric (lateral height)
open CapLens (frame)
variable {x y : E} {f g : C2 → C2} {A B : C2 →L[ℝ] C2} {p q : C2} {b : Tip} {d i : Bool}
    {s t u v a r : ℝ} {z : Y}

def size (a : ℝ) := (ContinuousLinearMap.id ℝ ℂ).prodMap
  ((a^2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)

theorem size_eq (a : ℝ) (p : C2) : size a p = dilate a p := rfl

theorem encode (h : 0 < a) (d : Bool) (p : C2) :
    encodeFlat d (a • p) = size a (encodeFlat d p) := by
  have m : lead d (a • p) = a • lead d p := by cases d <;> rfl
  have j : other d (a • p) = a • other d p := by cases d <;> rfl
  rw [size_eq,dilate,encodeFlat,m,j]
  apply Prod.ext
  · exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr h.ne')
  change (a • lead d p)^2 = (a^2 : ℝ) • (lead d p)^2
  rw [Complex.real_smul,Complex.real_smul,mul_pow,Complex.ofReal_pow]

theorem swap (a : ℝ) (p : C2) : affineChange (size a p) = size a (affineChange p) := by
  apply Prod.ext
  · rfl
  change p.1^2*((a^2:ℝ) • p.2) = (a^2:ℝ) • (p.1^2*p.2)
  rw [mul_smul_comm]

theorem adjust (h : 0 < a) (x : E) :
    a • (lateral (frame a x)) = size a (lateral x) := by
  rw [←BaseMetric.split x,CapLens.apply_frame]
  simp only [lateral,flat.symm_apply_apply,Prod.smul_mk,smul_inv_smul₀ h.ne',smul_smul,
    ←pow_two,size_eq,dilate]

theorem adjusted (h : 0 < a) (A B : C2 →L[ℝ] C2)
    (k : ∀ q, a • A q = size a (B q)) : lift A = (frame a).comp (lift B) := by
  apply ContinuousLinearMap.ext
  intro x
  have e : lateral (lift B x) = B (lateral x) := by simp [apply_lift,lateral]
  have q : A (lateral x) = lateral (frame a (lift B x)) :=
    smul_right_injective _ h.ne' ((k _).trans (by dsimp only; rw [adjust h,e]))
  rw [ContinuousLinearMap.comp_apply,apply_lift A,q,←show height (frame a (lift B x)) = height x by
    simp only [apply_lift,CapLens.apply_frame,height,flat.symm_apply_apply]]
  exact BaseMetric.split _

end Ricci5.Reframe
