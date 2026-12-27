import Ricci5.KummerBearingLinear
import Ricci5.KummerBearingRead
import Ricci5.KummerShelterPlane

/-! # A Cartesian sheet smooth at zero normalized period -/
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

open ProductAtlas
open BaseMetric (placed height lateral)

def coefficient (a : ℝ) (q : C2) := Radial.cutoff (a * flatNorm q)

def sheet (a b : ℝ) : Sheet C2 :=
  ⟨fun z => matrix a (b • z.1) z.2,
    fun z => coefficient a z.2 • b • field (b • z.1) z.2⟩

theorem at_zero (a : ℝ) : sheet a 0 = Shelter.plain := by
  have h : (fun z : Spin × C2 => coefficient a z.2 • (0:ℝ) • field ((0:ℝ) • z.1) z.2) =
      (fun _ => (0 : Spin →L[ℝ] C2)) := by
    funext z; apply ContinuousLinearMap.ext; intro w
    simp only [smul_apply,zero_smul,smul_zero,zero_apply]
  unfold sheet Shelter.plain
  rw [h]
  simp only [zero_smul,matrix_zero]

theorem family (k : 0 < flatNorm q) (a b : ℝ) (v : Spin) :
    Sheet.Moving (fun z : ℝ × ℝ => sheet z.1 z.2) (a,b) v q := by
  let t := ((a,b),v,q)
  let V := fun z : (ℝ × ℝ) × Spin × C2 => z.1.2 • z.2.1
  let P := fun z : (ℝ × ℝ) × Spin × C2 => z.2.2
  have m : ContDiffAt ℝ ∞ V t := contDiffAt_fst.snd.smul contDiffAt_snd.fst
  have n : ContDiffAt ℝ ∞ P t := contDiffAt_snd.snd
  constructor
  · have d := Horizon.plain_smooth (A:=fun z => z.1.1) (Q:=P) (p:=t)
      k contDiffAt_fst.fst m n
    exact smooth_read.contDiffAt.comp t d
  have l : ContDiffAt ℝ ∞ (fun z => coefficient z.1.1 (P z)) t := by
    apply Radial.cutoff_smooth.contDiffAt.comp (f:=fun z => z.1.1 * flatNorm (P z))
    unfold flatNorm; fun_prop
  exact l.smul (contDiffAt_fst.snd.smul (field_smooth k m n))

end Ricci5.Bearing
