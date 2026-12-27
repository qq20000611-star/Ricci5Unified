import Ricci5.KummerUpgradeGain

/-! # Invariance of pointwise positive definiteness under a fixed change of basis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {I : Type*} {l : Filter I} {f g : I → Field}

variable (L : BasisChange)

def adjoint (v : Ix → ℝ) (i : Ix) := grad v (L (e i))

theorem adjoint_ne {v : Ix → ℝ} (a : v ≠ 0) : adjoint L v ≠ 0 := by
  intro b
  apply a
  funext i
  have h (j : Ix) : grad v (L (e j)) = 0 := congrFun b j
  have e' := vec_expand ((grad v).comp L.toContinuousLinearMap) (L.symm (e i))
  simpa [h] using e'

theorem pos_change (h : pos q (change L.symm z)) : pos (q.transform L) z := by
  constructor
  · intro i j
    change ∑ k, ∑ l, L (e k) i * (q.A k l (change L.symm z) * L (e l) j) =
      ∑ k, ∑ l, L (e k) j * (q.A k l (change L.symm z) * L (e l) i)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    rw [show q.A m k (change L.symm z) = q.A k m (change L.symm z) from h.1 _ _]
    ring
  intro v b
  apply (h.2 _ (adjoint_ne L b)).trans_eq
  simp only [Kummer.AxisChart.form_eq,Kummer.AxisChart.mat_apply,Coeff.transform,adjoint,
    grad_apply,Finset.sum_mul,Finset.mul_sum]
  rw [swap_four,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Elliptic.change (d : Elliptic T α q (AtlasHeat.change L.symm z)) :
    Elliptic T α (q.transform L) z :=
  ⟨pos_change L d.1,fun i j => Local.total fun k => Local.total fun m =>
    (Local.const (L (e k) i)).mul (((d.2 k m).comp (g:=L.symm) L.symm.contDiff.contDiffAt).mul
      (Local.const (L (e m) j)))⟩

theorem joint_map :
    Tendsto (fun x : I × Y => (x.1,change L x.2))
      (joint l T z) (joint l T (change L z)) :=
  joint_fst.prodMk ((change_lim (g:=L) L.continuous.continuousAt).comp joint_snd)

theorem Converges.change (a : Converges l T f F (AtlasHeat.change L z)) :
    Converges l T (fun i => f i ∘ AtlasHeat.change L) (F ∘ AtlasHeat.change L) z :=
  Tendsto.comp (show Tendsto _ _ _ from a) (joint_map L)

end Ricci5.Upgrade
