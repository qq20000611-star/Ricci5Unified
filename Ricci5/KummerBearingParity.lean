import Ricci5.KummerBearingFamily

/-! # Evenness of both Cartesian coefficients in the normalized period -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Bearing

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}
open Kummer.Forms
open scoped Quaternion
variable {a : ℝ} {B : ℍ}

variable [FlatShape]

open scoped InnerProductSpace

omit [FlatShape] in
theorem square_neg (v : Spin) : Horizon.square (-v) = Horizon.square v := by
  simp [Horizon.square]

omit [FlatShape] in
theorem energy_neg (v : Spin) (q y : C2) :
    Horizon.energy (-v) q y = Horizon.energy v q y := by
  have e : Horizon.axis (-v) q y = -Horizon.axis v q y := by
    change ⟪Horizon.pure (-v) * quat q,quat y⟫_ℝ =
      -⟪Horizon.pure v * quat q,quat y⟫_ℝ
    simp
  simp only [Horizon.energy,Horizon.fibre,square_neg,e,neg_sq]

theorem matrix_neg (a : ℝ) (v : Spin) (q : C2) :
    matrix a (-v) q = matrix a v q := by
  have h : Horizon.energy (-v) q = Horizon.energy v q := funext (energy_neg v q)
  apply congrArg read
  funext j
  simp only [Horizon.plain,h]

omit [FlatShape] in
theorem vector_neg (v w : Spin) (q : C2) :
    vector (-v) w q = -vector v w q := by
  simp only [vector,square_neg,skew,map_neg,neg_mul,mul_neg,neg_sub_neg,←neg_sub (Horizon.pure v * Horizon.pure w) (Horizon.pure w * Horizon.pure v),smul_neg]

theorem even (a b : ℝ) : sheet a (-b) = sheet a b := by
  have l : (fun z : Spin × C2 => coefficient a z.2 • (-b) • field ((-b) • z.1) z.2) =
      fun z => coefficient a z.2 • b • field (b • z.1) z.2 := by
    funext z
    apply ContinuousLinearMap.ext; intro w
    simp only [smul_apply,apply_field,neg_smul,vector_neg,smul_neg,neg_neg]
  unfold sheet
  rw [l]
  simp only [neg_smul,matrix_neg]

end Ricci5.Bearing
