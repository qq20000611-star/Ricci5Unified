import Ricci5.KummerRecenterData

/-! # Projection of the feedback equation is exactly the scalar heat equation -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Recenter

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open VolumeRead CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open Kummer.Residual
open ALE (Spin radius)
open Kummer.PeriodFrame (magnitude lift)
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}
  {α : Spin} {bt bz bzz : ℝ} {W₀ Wt Wz Wzz F : Space4 → Mat4}

variable {K : Family} {p : Plane}
namespace Family
variable (k : K.Regular p)

include k

theorem Regular.derivatives (i : Fin 3) :
    HasDerivAt (fun s => K.moment i (s,p.2)) (K.rate p i) p.1 ∧
    DifferentiableAt ℝ (fun z => K.moment i (p.1,z)) p.2 ∧
    HasDerivAt (deriv fun z => K.moment i (p.1,z)) (K.twice p i) p.2 := by
  obtain ⟨_,t⟩ := k.time
  obtain ⟨_,s⟩ := k.space
  exact ⟨pull_rate t _,(pull_rate s.first (Profile.first (ALE.testAxis i))).differentiableAt,
    s.accel _⟩

theorem Regular.int (ξ : Frame Space4 I) : Admissible (K.area p) (K.interior ξ p) := by
  have a : 0 < K.area p := k.small.regular.positive
  have j := linear_int (Real.sqrt_pos.mpr a) k.deck ξ
  rw [Real.sq_sqrt a.le] at j
  exact (k.time.choose_spec.self_of_nhds.speed.admits.sub
    k.space.choose_spec.next.self_of_nhds.speed.admits).sub j

theorem Regular.identity (ξ : Frame Space4 I) :
    K.rate p - K.twice p = measure (K.area p) (K.interior ξ p) +
      (response (K.area p) (K.t p) (K.z p) (K.zz p) (K.field p) (K.axial p) +
        annular (K.area p) (K.field p)) := by
  have h : 0 < K.area p := k.small.regular.positive
  rw [interior,measure_heat h k.deck k.time.choose_spec.self_of_nhds.speed.admits
    k.space.choose_spec.next.self_of_nhds.speed.admits]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,rate,twice,VolumeRead.second,response,measure]
  ring

theorem Regular.project (ξ : Frame Space4 I) :
    pick (K.phase p) (K.corrected ξ p) = rotate (K.phase p) (K.rate p - K.twice p) := by
  have g := k.small
  rw [corrected,pick_minus _ (k.int ξ) (g.int _),g.injection,sub_neg_eq_add,k.identity ξ]
  unfold pick side drift rotate
  rw [← ALE.world_add]
  congr 1
  funext i
  simp only [Pi.add_apply,add_div]
  rfl

end Family

end Ricci5.Recenter
