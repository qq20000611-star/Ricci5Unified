import Ricci5.KummerA1AlongHolder

/-! # Global Hölder regularity of the solution and of all forced solutions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


theorem path_value_le (A : VecPath) (i : N) : |A i last| ≤ ‖A‖ :=
  (Real.norm_eq_abs _).symm.trans_le
    (((A i).norm_coe_le_norm last).trans (norm_le_pi_norm A i))

theorem SmallODE.reg_end {n k : ℕ} (h : SmallODE S T R M) (p : Fraction a)
    (m : ∀ i j, Reg (cyl S T R) a n (M i j)) (v : ∀ i, Reg (cyl S T R) a k (V i))
    (i : N) : Reg (cyl S T R) a 0 (endpoint M V i) := by
  have l := h.paths_holder (uniform_mat p m) (uniform_vec v)
  obtain ⟨C,c,g⟩ := l.b
  obtain ⟨L,d,f⟩ := l.h
  refine reg0 (h.smooth_end (fun i => (v i).smooth) i)
    ⟨⟨C,c,fun z j => (path_value_le (paths M V z) i).trans (g z j)⟩,L,d,?_⟩
  intro z e y j r b t
  exact (path_value_le (paths M V y-paths M V z) i).trans (f z e y j r b t)

theorem IntegralODE.reg0 {n k : ℕ} (q : IntegralODE (cyl S T R) M V A)
    (h : SmallODE S T R M) (p : Fraction a) (m : ∀ i j, Reg (cyl S T R) a n (M i j))
    (v : ∀ i, Reg (cyl S T R) a k (V i)) (g : ∀ i, Axial (cyl S T R) (V i))
    (f : ∀ i, Smooth (cyl S T R) (A i)) (i : N) :
    Reg (cyl S T R) a 0 (A i) :=
  (h.reg_end p m v i).congr (q.end h (fun i => (v i).smooth) g f i)

end Ricci5.Kummer.AxisChart
