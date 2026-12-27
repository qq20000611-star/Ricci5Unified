import Ricci5.KummerFoliationALE

/-! # The physical quadratic strain term in the Euler matrix pairing -/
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

theorem sandwich (M : Mat4) (e : Form Space4) (s : Mark.Symm e) (i j : Fin 4) :
    e (unit i) (Spatial.sharp M (e (unit j))) = (mat e * M⁻¹ * mat e) i j := by
  let v := Spatial.sharp M (e (unit j))
  have k (l : Fin 4) : v l = ∑ u, M⁻¹ l u * mat e u j := by
    simp only [v,Spatial.sharp_apply,mat,Matrix.of_apply,s (unit j)]
  have p := congrArg (e (unit i)) (Spatial.expand v).symm
  rw [p]
  simp only [map_sum,map_smul,smul_eq_mul,k]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,mat,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm]

namespace Good
variable (h : Good B V p)
include h

theorem strain2 (i j : Fin 4) :
    let b := drift (motion B V) p
    let g := bundleJet (base B) p
    b.flow g (unit i) (inverse B p (b.firstForm g (unit j))) =
      (ALE.strain B V p.1 p.2 * (ALE.sym (B p.1) p.2)⁻¹ * ALE.strain B V p.1 p.2) i j := by
  have s := (h.splitting (Spatial.standard 4)).split.toSym.s_symm
  have e : Mark.Symm (move (base B) (motion B V) p) := s
  dsimp only
  rw [←h.strain]
  exact (move_apply _ _ _ _ _).symm.trans (sandwich _ _ e _ _)

theorem axial (i j : Fin 4) :
    let b := drift (motion B V) p
    let g := bundleJet (base B) p
    b.acceleration g (unit i) (unit j) - b.flow g (unit i) (inverse B p (b.firstForm g (unit j))) =
      ALE.axial B V p.1 p.2 i j := by
  dsimp only
  rw [h.strain2 i j,ALE.axial,Matrix.sub_apply,←h.acceleration_eq,←Shift.split_Q]
  rfl

end Good

end Ricci5.Foliation
