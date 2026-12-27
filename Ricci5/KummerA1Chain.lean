import Ricci5.KummerA1Map

/-! # Space and time formulas for a pullback by a moving spatial map -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {φ : Position} {D D' : Set Y} {F : Scalar}

theorem lift_deriv (f : Smooth D' F) (g : smoothMap D φ) (v : MapsTo (lift φ) D D')
    (j : Dir) {z : Y} (p : z ∈ D) :
    pd j (F ∘ lift φ) z =
      clockUnit j * Dt F (lift φ z) +
        ∑ i, pd j (part φ i) z * X i F (lift φ z) := by
  let y := lift φ z
  let x := ∑ i, pd j (part φ i) z • e i
  have h : pd j (F ∘ lift φ) z = fderiv ℝ F y (clockUnit j,x) := by
    apply (f.compose g v).read _ p
    exact (f.diff (v p)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (g.line p j) (by simp)
  rw [h,show (clockUnit j,x) = clockUnit j • dir none + (0,x) by simp [dir,Prod.mk_add_mk],
    map_add,map_smul,smul_eq_mul]
  have u : ((0:ℝ),x) = ∑ i, pd j (part φ i) z • dir (some i) := by
    apply Prod.ext
    · simp [Prod.fst_sum,dir]
    · simp [Prod.snd_sum,dir,x]
  rw [u,map_sum]
  simp only [map_smul,smul_eq_mul,Dt,pd,X,y]

theorem lift_spatial (f : Smooth D' F) (g : smoothMap D φ) (v : MapsTo (lift φ) D D')
    (j : Ix) :
    EqOn (X j (F ∘ lift φ)) (fun z => ∑ i, X j (part φ i) z * X i F (lift φ z)) D := by
  intro z l
  simp [X,lift_deriv f g v _ l,clockUnit]

theorem lift_time (f : Smooth D' F) (g : smoothMap D φ) (v : MapsTo (lift φ) D D') :
    EqOn (Dt (F ∘ lift φ))
      (fun z => Dt F (lift φ z) + ∑ i, Dt (part φ i) z * X i F (lift φ z)) D := by
  intro z l
  simp [Dt,lift_deriv f g v _ l,clockUnit]

end Ricci5.Kummer.AxisChart
