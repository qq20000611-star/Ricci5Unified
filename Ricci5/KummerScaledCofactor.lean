import Ricci5.LocalCoefficientExtension
import Ricci5.KummerCofactorHolder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coefficients on a unit ball obtained by rescaling a translated
Monge–Ampère equation. The global extension freezes at the centre matrix
outside the ball of radius two; its Hölder seminorm and its oscillation
both tend to zero with the chart scale, uniformly in the translation. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Forms
open Ricci5.Analysis CanonicalForm CapMetric MetricRigidity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def pairEntry (A B : RealJet) (i j : Fin 4) := cofactorReal (midpoint (leviJet A) (leviJet B)) i j

theorem scaled_cofactor_extension {D : X → RealJet} (p : X) {α C R r : ℝ}
    (ha : 0≤α) (h1 : α≤1) (hC : 0≤C) (hr : 0<r) (hR : 4*r<R)
    (hold : ∀ x∈ball p R, ∀ y∈ball p R, ‖D x-D y‖≤C*dist x y^α)
    (v : X) (hv : ‖v‖≤1) (i j : Fin 4) :
    let q := fun x : X => p+r • x
    let c := pairEntry (D p) (D p) i j
    let a := fun x : X => pairEntry (D (q (x+v))) (D (q x)) i j
    let ext := freezeOutside (0:X) c a
    let M := C*(4*r)^α
    let K := (C/2)*r^α
    (∀ x, |ext x-c|≤M) ∧ (∀ x y, |ext x-ext y|≤(K+M)*dist x y^α) ∧
      (∀ x∈closedBall (0:X) 1, ext x=a x) ∧ (∀ x, 2≤‖x‖ → ext x=c) := by
  dsimp only
  let q := fun x : X => p+r • x
  have normq (x : X) : dist (q x) p=r*‖x‖ := by
    simp [q,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have distq (x y : X) : dist (q x) (q y)=r*dist x y := by
    simp [q,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have norm4 {x : X} (hx : x∈ball (0:X) 3) : ‖x‖≤4 ∧ ‖x+v‖≤4 := by
    have e : ‖x‖<3 := by simpa using mem_ball.mp hx
    constructor <;> linarith [norm_add_le x v]
  have reach (x : X) (hx : ‖x‖≤4) : dist (q x) p≤4*r := by
    rw [normq,mul_comm (4:ℝ)]; exact mul_le_mul_of_nonneg_left hx hr.le
  have hit (x : X) (hx : ‖x‖≤4) : q x∈ball p R := mem_ball.mpr ((reach x hx).trans_lt hR)
  have origin : p∈ball p R := mem_ball_self (by linarith)
  have diff (x : X) (hx : ‖x‖≤4) : ‖D (q x)-D p‖≤C*(4*r)^α :=
    (hold _ (hit _ hx) _ origin).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (reach x hx) ha) hC)
  have both {x y : X} (hx : x∈ball (0:X) 3) (hy : y∈ball (0:X) 3) :
      |pairEntry (D (q (x+v))) (D (q x)) i j-pairEntry (D (q (y+v))) (D (q y)) i j|≤
        (C/2)*r^α*dist x y^α := by
    have a := hold _ (hit (x+v) (norm4 hx).2) _ (hit (y+v) (norm4 hy).2)
    have b := hold _ (hit x (norm4 hx).1) _ (hit y (norm4 hy).1)
    rw [distq,dist_add_right,Real.mul_rpow hr.le dist_nonneg] at a
    rw [distq,Real.mul_rpow hr.le dist_nonneg] at b
    have d := midpoint_entry_oscillation (D (q (x+v))) (D (q x)) (D (q (y+v))) (D (q y)) i j
    unfold pairEntry; linarith
  let c := pairEntry (D p) (D p) i j
  let a := fun x : X => pairEntry (D (q (x+v))) (D (q x)) i j
  have osc (x : X) (hx : x∈ball (0:X) 3) : |a x-c|≤C*(4*r)^α := by
    have d := midpoint_entry_oscillation (D (q (x+v))) (D (q x)) (D p) (D p) i j
    have e := diff (x+v) (norm4 hx).2
    have f := diff x (norm4 hx).1
    change |cofactorReal _ i j-cofactorReal _ i j|≤_
    linarith [mul_nonneg hC (Real.rpow_nonneg (show (0:ℝ)≤4*r by positivity) α)]
  obtain ⟨e,f,g,k⟩ := freezeOutside_control (0:X) ha h1 (by positivity) (by positivity) osc (fun _ hx _ hy => both hx hy)
  exact ⟨e,f,g,fun x hx => k x (by simpa using hx)⟩

end Ricci5.Kummer.Forms
