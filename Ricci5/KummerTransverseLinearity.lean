import Ricci5.KummerTransverseIntegrable

/-! # Genuine real linearity, with all integrability obligations proved for continuous inputs -/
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

def Eligible (A : Bool → C2 → Form C2) : Prop := Match A ∧ ∀ d, Continuous (A d)

theorem material_sub (A G : Bool → C2 → Form C2) : material (A-G) = material A - material G := by
  funext x i j
  rfl

theorem material_scale (A : Bool → C2 → Form C2) (t : ℝ) :
    material (t • A) = t • material A := by
  funext x i j
  rfl

theorem Kernel.scale (J : Kernel) (t : ℝ) :
    J.read b (t • Q) = t * J.read b Q := by
  have g (y) : J.test b (t • Q) y = t * J.test b Q y := by
    simp only [test,CapTest.adapt,Pi.smul_apply,ALE.inBasis_smul,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_left_comm t]
  simp only [read,g,integral_const_mul]

variable [FlatShape]

theorem Eligible.int (h : Eligible A) (p : 0 < b) (q : Real.sqrt b ≤ 1/144) (J : Kernel) :
    Integrable (J.test b (material A)) VolumeRead.fixed := by
  have e : Observed (univ : Set Unit) (fun _ => b) (fun _ => A) :=
    ⟨continuousOn_const,fun _ _ => ⟨p,q,h.1⟩,fun d => ((h.2 d).comp continuous_snd).continuousOn⟩
  obtain ⟨_,_,l⟩ := e.paid isCompact_univ
  exact integrable (l () (mem_univ _)) q J

theorem Kernel.sub {G : Bool → C2 → Form C2} (J : Kernel)
    (h : Eligible A) (l : Eligible G) (p : 0 < b) (q : Real.sqrt b ≤ 1/144) :
    J.read b (material (A-G)) = J.read b (material A) - J.read b (material G) := by
  rw [read,read,read,material_sub,←integral_sub (h.int p q J) (l.int p q J)]
  simp only [test,CapTest.adapt,Pi.sub_apply,ALE.inBasis_sub,Matrix.sub_apply,mul_sub,
    Finset.sum_sub_distrib]

end Ricci5.Transverse
