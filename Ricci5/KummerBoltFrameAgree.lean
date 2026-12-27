import Ricci5.KummerBoltFrameProbes

/-! # Identification of both normal representatives throughout the regular Euler region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

open Kummer.Residual
variable {H : Bool → C2 → Form C2} {A : C2 → Form C2} {ξ : ALE.Spin}
  {Q : Space4 → Mat4}

variable [FlatShape]

def sample (ξ : ALE.Spin) (H : Bool → C2 → Form C2) (i : Fin 4) : Probe :=
  fun d p L => Matrix.of fun j k => differentiated ξ (H d) (encode p)
    (encode (L i)) (encode (L j)) (encode (L k))

theorem sample_smooth (k : Mark.Band ξ) (f : ∀ d, ContDiff ℝ 2 (H d)) (i : Fin 4) :
    Smooth 1 (sample ξ H i) := by
  intro d j l
  have e (v : Fin 4) :
      ContDiff ℝ 1 (fun y : C2 × (Fin 4 → C2) => encode (y.2 v)) := by fun_prop
  exact ((((differentiated_smooth k (f d)).comp (encode.contDiff.comp contDiff_fst)).clm_apply
    (e i)).clm_apply (e j)).clm_apply (e l)

theorem tensor_agrees (ha : 0 < a) (e : Match H) :
    Agrees a (tensor H) (Spatial.project a (CapTest.transform a (material H))) := by
  intro x h d
  funext i j
  rw [Spatial.project_apply,pulled ha h e d,eval ha h,
    Spatial.θ_basis ha h,Spatial.θ_basis ha h]
  rfl

theorem sample_agrees (ha : 0 < a) (k : Mark.Band ξ) (g : PeriodFrame.magnitude ξ = a^2)
    (e : Match H) (f : ∀ d, ContDiff ℝ 2 (H d)) (i : Fin 4) :
    Agrees a (sample ξ H i)
      (frameNabla a (Spatial.project a (CapTest.transform a (material H))) i) := by
  intro x h d
  funext j l
  have q := CapTest.smooth ha h (material_smooth (f false) (ALE.from_mem ha h))
  rw [Spatial.project_nabla ha h (q.differentiableAt (by norm_num)),
    gradient ha h k g e f d,jacobian ha h,jacobian ha h,jacobian ha h,
    Spatial.θ_basis ha h,Spatial.θ_basis ha h,Spatial.θ_basis ha h]
  rfl

end Ricci5.BoltFrame
