import Ricci5.KummerPencilPulse
import Ricci5.KummerB4ResidualTensor
import Ricci5.KummerB4Reassemble
import Ricci5.KummerB4OperatorSmooth
import Ricci5.KummerB4Nonlinear

/-! # A bundled Lichnerowicz Laplacian for arbitrary finite-dimensional frames -/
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
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def curveForm (g : Jet V) (b : Sharp V) : Tri V V :=
  let A := christ b g.d
  let D := dc b g
  slot3 y z x => D x y z - D y x z + A x (A y z) - A y (A x z)

variable (f : Frame V ι)

def lapForm (g : Jet V) (b : Sharp V) (l : Jet V) : Form V :=
  let R := curveForm g b
  let H := hess (christ b g.d) (dc b g) l
  bundle2 (fun x y => (∑ i, H (f.e i) (b (f.l i)) x y) +
    (∑ i, l.val (R x y (f.e i)) (b (f.l i))) + (∑ i, l.val (R y x (f.e i)) (b (f.l i))) -
    (∑ i, f.l i (R x (b (l.val y)) (f.e i))) - ∑ i, f.l i (R y (b (l.val x)) (f.e i)))
    (by intros; simp only [map_add,_root_.add_apply,Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul,_root_.smul_apply,smul_eq_mul,←Finset.mul_sum]; ring)
    (by intros; simp only [map_add,_root_.add_apply,Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul,_root_.smul_apply,smul_eq_mul,←Finset.mul_sum]; ring)

variable {g l : Jet V} {b : Sharp V} {x y : V}
theorem lap_apply : lapForm f g b l x y = lich f g b l x y := rfl

theorem lap_sym (s : l.Sym) (x y : V) : lapForm f g b l x y = lapForm f g b l y x := by
  rw [lap_apply,lap_apply,lich,lich]
  have h : rough f g b l x y = rough f g b l y x :=
    Finset.sum_congr rfl fun _ _ => s.hess_sym _ _ _ _ _ _
  rw [h]; ring

end Ricci5.Pencil
