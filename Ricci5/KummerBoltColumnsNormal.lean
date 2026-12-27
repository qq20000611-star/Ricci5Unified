import Ricci5.KummerBoltColumnsOpen
import Ricci5.KummerBoltColumnsControl

/-! # Transfer of both normal representatives and the heat equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltColumns

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open scoped Quaternion RealInnerProductSpace
open Matrix
open scoped Matrix.Norms.Elementwise
variable {ψ r : ℝ} {x y : Space4} {z : EulerShell} {v : OpenChart} {A : Mat4}

variable {F G B : Space4 → Mat4}

def normal_of {n : ℕ} (q : NormalMatrix 1 F n)
    (h : ∀ z ∈ regularBox 1, G (coords z) = F (coords z)) : NormalMatrix 1 G n where
  val := q.val
  smooth := q.smooth
  agrees z m := (h z m).trans (q.agrees z m)
  phi := q.phi
  psi := q.psi

def normal (q : NormalTensor 1 F) : NormalTensor 1 (sliceMatrix one_pos (field F)) where
  tensor := normal_of q.tensor (fun _ m => recover F m)
  covariant i := normal_of (q.covariant i) (fun _ m => frameNabla_germ 1 (germ F m) i)

def heat (q : NormalTensor 1 F) (s : ∀ x ∈ chart 1, (F x)ᵀ = F x)
    (t : ∀ x ∈ chart 1, (F x).trace = 0)
    (l : ∀ x ∈ chart 1, tensorLichnerowicz 1 F x = G x - B x) :
    HeatSlice one_pos 1 (field F) (field G) (field B) where
  normal := normal q
  symmetric z m := by rw [recover F m,s _ (coords_chart m)]
  trace z m := by rw [recover F m,t _ (coords_chart m)]
  equation z m := by
    have e : (fun w => field G w - (1:ℝ) • field B w) = field (fun y => G y - B y) := by
      funext w
      simp only [field,one_smul,map_sub]
    rw [lich_germ 1 (germ F m),l _ (coords_chart m),e,recover _ m]

end Ricci5.BoltColumns
