import Ricci5.KummerPencilHorizontal

/-! # Reading the connection in the three fixed phase directions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}

namespace Sheet
variable {H : Sheet X}

def basis (i : Fin 3) : Spin := Pi.basisFun ℝ (Fin 3) i

theorem resolve (K : Spin →L[ℝ] W) (l : Spin) :
    ∑ i, l i • K (basis i) = K l := by
  simpa only [map_sum,map_smul,Pi.basisFun_repr,basis] using
    congrArg K ((Pi.basisFun ℝ (Fin 3)).sum_repr l)

def column (H : Sheet X) (i : Fin 3) (z : Spin × X) := H.lift z (basis i)
def pulse (H : Sheet X) (u : Stroke) (x : X) : Balance.Pulse X (Fin 3) :=
  ⟨fun i => data (H.column i) u x,u.slope,u.bend,u.speed⟩

theorem at_column (H : Sheet X) (u : Stroke) (x : X) (i : Fin 3) :
    ((H.pulse u x).vector i).x = H.lift (u.value,x) (basis i) := rfl

variable (g : H.Regular u.value x)
include g

theorem d_column (i : Fin 3) (p : Space X) :
    ((H.pulse u x).vector i).d p = first H.lift u x p (basis i) :=
  fixed ((smooth g.2).differentiableAt (by simp)) (basis i) p

theorem t_column (i : Fin 3) :
    ((H.pulse u x).vector i).t = ticks H.lift u x (basis i) :=
  fixed (g.2.differentiableAt (by simp)) (basis i) (u.speed,0)

theorem dd_column (i : Fin 3) (p y : Space X) :
    ((H.pulse u x).vector i).dd p y = second H.lift u x p y (basis i) := by
  have h := mixed_apply (smooth g.2) (A:=fun _ => basis i) contDiffAt_const
    (fun x => hasFDerivAt_const _ x) p y
  simp only [zero_apply,map_zero,zero_add] at h
  exact h

end Sheet

end Ricci5.Pencil
