import Ricci5.KummerReframeScale

/-! # The two normalized transverse changes of coordinates at the level of tangent maps -/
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

theorem leading (d : Bool) (a : ℝ) (p : C2) : lead d (a • p) = a • lead d p := by
  cases d <;> rfl

theorem lead_ne (h : 0 < a) (e : lead d p ≠ 0) : lead d (a • p) ≠ 0 := by
  rw [leading]; exact smul_ne_zero h.ne' e

variable [FlatShape]

theorem encode_smooth (e : lead d p ≠ 0) : ContDiffAt ℝ ∞ (encodeFlat d) p :=
  ((encode_analytic d e).restrict_scalars ℝ).of_le (by norm_num)

theorem swap_smooth (e : p.1 ≠ 0) : ContDiffAt ℝ ∞ affineChange p :=
  ((affineChange_analytic e).restrict_scalars ℝ).of_le (by norm_num)

theorem encode_jac (h : 0 < a) (e : lead d p ≠ 0) :
    lift (fderiv ℝ (encodeFlat d) (a • p)) = (frame a).comp (lift (fderiv ℝ (encodeFlat d) p)) := by
  let D := a • ContinuousLinearMap.id ℝ C2
  have m : encodeFlat d ∘ D = size a ∘ encodeFlat d := funext (encode h d)
  have u : HasFDerivAt (encodeFlat d ∘ D)
      ((fderiv ℝ (encodeFlat d) (a • p)).comp D) p :=
    ((encode_smooth (lead_ne h e)).differentiableAt (by norm_num)).hasFDerivAt.comp p D.hasFDerivAt
  rw [m] at u
  have v := (size a).hasFDerivAt.comp p
    ((encode_smooth e).differentiableAt (by norm_num)).hasFDerivAt
  apply adjusted h
  intro q
  simpa only [D,ContinuousLinearMap.comp_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,map_smul] using DFunLike.congr_fun (u.unique v) q

theorem swap_jac (h : 0 < a) (e : p.1 ≠ 0) :
    (lift (fderiv ℝ affineChange (size a p))).comp (frame a) =
      (frame a).comp (lift (fderiv ℝ affineChange p)) := by
  have m : affineChange ∘ size a = size a ∘ affineChange := funext (swap a)
  have q := ((swap_smooth (show (size a p).1 ≠ 0 from e)).differentiableAt
    (by norm_num)).hasFDerivAt.comp p (size a).hasFDerivAt
  rw [m] at q
  have g := q.unique ((size a).hasFDerivAt.comp p
    ((swap_smooth e).differentiableAt (by norm_num)).hasFDerivAt)
  apply ContinuousLinearMap.ext
  intro x
  have b : fderiv ℝ affineChange (size a p) (lateral (frame a x)) =
      lateral (frame a (lift (fderiv ℝ affineChange p) x)) := by
    apply smul_right_injective _ h.ne'
    dsimp only
    rw [←map_smul,adjust h,adjust h,show lateral (lift (fderiv ℝ affineChange p) x) =
      fderiv ℝ affineChange p (lateral x) by simp [apply_lift,lateral]]
    exact DFunLike.congr_fun g (lateral x)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,apply_lift,b,
    ←BaseMetric.split (frame a (lift _ x))]
  congr 2

end Ricci5.Reframe
