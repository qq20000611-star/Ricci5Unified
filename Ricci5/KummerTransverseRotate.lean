import Ricci5.KummerTransverseUniform
import Ricci5.KummerProductAtlasProduct

/-! # The rotation back to physical period coordinates as a smooth linear multiplier -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

open ALE (rad amp Spin)
variable {H : ι → Y → Bool → C2 → Form C2} {B : Field}
  {A : Bool → C2 → Form C2} {Q : Space4 → Mat4}

variable {J : Kernel}
open EguchiHanson.AngularForms

open Kummer.PeriodFrame
open scoped Quaternion
variable {ξ v : Spin} {A₀ : Y → Spin} {u₀ v₀ : ι → Field} {P : ι → Y → Spin}
  {H' : ι → Y → Bool → C2 → Form C2}

def Vector (L : Prefixes ι T) (α : ℝ) (P : ι → Y → Spin) (z : Y) :=
  ∀ i, Uniform L α (fun a y => P a y i) z

theorem minus (h : Uniform L α u₀ z) (k : Uniform L α v₀ z) :
    Uniform L α (fun a y => u₀ a y - v₀ a y) z := by
  simpa only [neg_one_mul,sub_eq_add_neg] using! h.add (k.mul (Local.const (-1)))

def rotation (ξ : Spin) : Spin →ₗ[ℝ] Spin where
  toFun := Recenter.rotate ξ
  map_add' x y := by
    unfold Recenter.rotate
    rw [← ALE.world_add]
    congr 1
    funext i
    rw [Pi.add_apply,Pi.add_apply,add_div]
  map_smul' r x := by
    simp only [Recenter.rotate,RingHom.id_apply,← ALE.world_mul]
    congr 1
    funext i
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_assoc]

theorem rotation_reg (h : Mark.Band ξ) (u : Spin) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun v => Recenter.rotate v u i) ξ := by
  have l := (lift_smoothAt h.1).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have t : ContDiffAt ℝ 1 (fun v => star (lift v)) ξ :=
    ALE.conjugate.contDiff.contDiffAt.comp ξ l
  exact (contDiff_apply ℝ ℝ i).contDiffAt.comp _
    (ALE.flat.contDiff.contDiffAt.comp ξ ((l.mul (contDiffAt_const (c:=ALE.body
      (fun j => u j/Real.pi^2)))).mul t))

theorem Vector.rotate (q : Vector L α P z) (h : Mild T α A₀ z) (k : Mark.Band (A₀ z)) :
    Vector L α (fun a y => Recenter.rotate (A₀ y) (P a y)) z := by
  intro i
  have d (j : Fin 3) := (q j).mul (h.comp (rotation_reg k (Spatial.unit j) i)).scalar
  refine (Uniform.total d).congr (Eventually.of_forall fun y a => ?_)
  have e := congrArg (rotation (A₀ y)) (Spatial.expand (P a y))
  rw [map_sum] at e
  simp only [map_smul] at e
  have t := congrFun e i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at t
  simp only [Function.comp_apply,mul_comm]
  exact t

end Ricci5.Transverse
