import Ricci5.KummerB4HeatGrid

/-! # Reading scalar samples with constants independent of components -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}

variable {D : Set Y} {F : Field} {M r α : ℝ} {d : Sample D → ℝ}

def Tested (D : Set Y) (F : Field) (M : ℝ) (d : Sample D → ℝ) :=
  ∀ i : Sample D, |F i.z| ≤ M ∧ |F i.y-F i.z| ≤ M * d i

namespace Tested

theorem bdd (h : Tested D F M d) : Bdd D F M :=
  fun z hz => (h (Sample.diag z hz)).1

theorem osc (h : Tested D F M (fun i => i.h^α)) : Osc D F α M :=
  fun z hz y hy l p k => (h ⟨z,y,hz,hy,l,p,k⟩).2

theorem tick (h : Tested D F M (fun i => i.firstGap α)) : Tick D F (1+α) M := by
  intro z hz y hy l p k e
  have b := (h ⟨z,y,hz,hy,l,p,k⟩).2
  simpa only [Sample.firstGap,e,ite_true] using b

theorem annular (h : Tested D F M (fun i => (i.h/r)^α)) (p : 0 < r) :
    Osc D F α (M/r^α) := by
  intro z hz y hy l u k
  refine (h ⟨z,y,hz,hy,l,u,k⟩).2.trans_eq ?_
  change M * (l/r)^α = _
  rw [Real.div_rpow u.le p.le]
  ring

theorem read {I U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g : Grid I} {f : Points I → U} {w : I → ℝ}
    (h : H g w f) (l : U →L[ℝ] ℝ) (u : ‖l‖ ≤ 1) (q : Sample D → I)
    (scale : ∀ i, h.cost * w (q i) = M) (gap : ∀ i, g.gap (q i) = d i)
    (left : ∀ i, F i.z = l (f (q i,false))) (right : ∀ i, F i.y = l (f (q i,true))) :
    Tested D F M d := by
  intro i
  have bound (v : U) : |l v| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs,one_mul] using l.le_of_opNorm_le u v
  rw [left,right,←map_sub,←scale i,←gap i]
  exact ⟨(bound _).trans (h.val _),(bound _).trans (h.diff _)⟩

end Tested

end FlatCylinder

end Ricci5.Kummer.Residual
