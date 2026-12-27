import Ricci5.KummerFoliationEntries

/-! # The vector-field Jacobian and both metric slots of its Lie derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

theorem jac (d : DifferentiableAt ℝ W p) (i j : Fin 4) :
    ALE.vectorJac (leaf W p.1) p.2 i j = fderiv ℝ W p (up (unit j)) i := by
  have h := (hasFDerivAt_apply (𝕜:=ℝ) i (W p)).comp p.2 (d.hasFDerivAt.comp p.2 (inc p))
  exact DFunLike.congr_fun h.fderiv (unit j)

theorem material (d : DifferentiableAt ℝ W p) (H : Space Space4 → Form Space4) (i j : Fin 4) :
    ALE.material (ALE.vectorJac (leaf W p.1) p.2) (entries H p.1 p.2) i j =
      H p (fderiv ℝ W p (up (unit i))) (unit j) + H p (unit i) (fderiv ℝ W p (up (unit j))) := by
  have m (v : Space4) : H p v (unit j) = ∑ k, v k * H p (unit k) (unit j) := by
    have e := congrArg (fun x => H p x (unit j)) (Spatial.expand v).symm
    simpa only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul] using! e
  have n (v : Space4) : H p (unit i) v = ∑ k, H p (unit i) (unit k) * v k := by
    have e := congrArg (H p (unit i)) (Spatial.expand v).symm
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using! e
  rw [m,n]
  simp only [ALE.material,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,jac d]
  rfl

theorem change (d : DifferentiableAt ℝ H p) (u : DifferentiableAt ℝ W p) :
    entries (move H W) p.1 p.2 =
      ALE.changeRate (entries H) (leaf W p.1) p.1 p.2 := by
  funext i j
  rw [ALE.changeRate,ALE.lie_eq,Matrix.sub_apply,Matrix.of_apply,Matrix.add_apply,
    material u,along_space d,along_axis d]
  change move H W p (unit i) (unit j) = _
  rw [formula d]
  ring

end Ricci5.Foliation
