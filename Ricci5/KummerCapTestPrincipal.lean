import Ricci5.KummerCapTestEuler
import Ricci5.KummerFoliationEntries

/-! # Applying the actual transverse principal operator in fixed radial variables -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open Kummer.Residual
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}

open Spatial (raw raiseRaw)

def linear (ξ : Frame Space4 I) (b : ℝ) (Q : Space4 → Mat4) (x : Space4) :=
  let g := spatial (raw b) x
  let d := raiseRaw b x
  Foliation.mat (-Spatial.operator ξ (hess (christ d g.d) (dc d g)
    (spatial (form ∘ Q) x)) d)

structure Regular (Q : Space4 → Mat4) (x : Space4) : Prop where
  diff : ContDiffAt ℝ 2 (form ∘ Q) x
  sym : ∀ᶠ y in 𝓝 x, Mark.Symm (form (Q y))

theorem actual (hb : 0 < b) (hx : x ∈ chart 0) (d : Regular Q x)
    (ξ : Frame Space4 I) (v w : Space4) :
    form (linear ξ b Q x) v w =
      lich ξ (spatial (raw b) x) (raiseRaw b x) (spatial (form ∘ Q) x) v w := by
  simp only [linear,Foliation.recover,_root_.neg_apply,Spatial.operator_apply,
    principal_eq ξ (Spatial.regular_raw hb hx).metric (spatial_sym d.diff d.sym),neg_neg]

theorem match_frame (ha : 0 < a) (m : x ∈ chart a) (d : Regular Q (fromEuler a x))
    (ξ : Frame Space4 I) :
    frame a (linear ξ (a^2) Q) x =
      tensorLichnerowicz a (Spatial.project a (transform a Q)) x := by
  have s : Mark.Symm (transform a Q x) := by
    intro v w
    rw [(pull ha m Q).self_of_nhds,(pull ha m Q).self_of_nhds]
    exact d.sym.self_of_nhds _ _
  have h := ALE.from_mem ha m
  rw [← coordinates ha m]
  funext i j
  rw [Spatial.project_apply,(pull ha m _).self_of_nhds,Function.comp_apply,
    actual (sq_pos_of_pos ha) h d,← Spatial.project_lich ha m ξ (smooth ha m d.diff) s]
  exact (Spatial.pull_lich (Spatial.pull_raw ha m) (Spatial.regular_raw (sq_pos_of_pos ha) h).metric
    (Spatial.regular_EH ha m).metric (pulls ha m d.diff) ξ _ _).symm

end Ricci5.CapTest
