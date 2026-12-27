import Ricci5.KummerTransverseTest

/-! # Uniformity for affine tensor families evaluated on parameter dependent vectors -/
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

def Controlled (L : Prefixes ι T) (α : ℝ) (H : ι → Y → Bool → C2 → Form C2) (z : Y) :=
  ∀ d p v w, Germ L α (fun q a y => H a y d q v w) p z

def axis (i : Fin 4) := encode.symm (Spatial.unit i)

theorem expand (v : C2) : ∑ i, encode v i • axis i = v := by
  unfold axis
  simpa only [map_sum,map_smul,ContinuousLinearEquiv.symm_apply_apply] using
    congrArg encode.symm (Spatial.expand (encode v))

theorem evaluate (A : Form C2) (v w : C2) :
    (∑ i, ∑ j, (encode v i * encode w j) * A (axis i) (axis j)) = A v w := by
  have e := congrArg₂ (fun a b => A a b) (expand v) (expand w)
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
    Finset.mul_sum] at e
  rw [←e,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Controlled.eval (h : Controlled L α H z) (g : Mild T α B z)
    {m : Space4 → C2} (c : ContinuousAt m u) (d : Bool)
    {V W : Space4 × ℝ → C2} (s : ContDiffAt ℝ 1 V (u,B z)) (t : ContDiffAt ℝ 1 W (u,B z)) :
    Germ L α (fun x a y => H a y d (m x) (V (x,B y)) (W (x,B y))) u z := by
  have e : (fun x a y => H a y d (m x) (V (x,B y)) (W (x,B y))) =
      (fun x a y => ∑ i, ∑ j, (encode (V (x,B y)) i * encode (W (x,B y)) j) *
        H a y d (m x) (axis i) (axis j)) := by
    funext x a y
    exact (evaluate _ _ _).symm
  rw [e]
  apply Germ.sum
  intro i
  apply Germ.sum
  intro j
  have r := (h d (m u) (axis i) (axis j)).map c
  refine r.mul (smooth g (φ:=fun x => encode (V x) i * encode (W x) j) ?_)
  exact (((contDiff_apply ℝ ℝ i).contDiffAt.comp _ (encode.contDiff.contDiffAt.comp _ s))).mul
    ((contDiff_apply ℝ ℝ j).contDiffAt.comp _ (encode.contDiff.contDiffAt.comp _ t))

end Ricci5.Transverse
