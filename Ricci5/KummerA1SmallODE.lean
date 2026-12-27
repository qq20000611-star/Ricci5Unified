import Ricci5.KummerA1Along

/-! # A common interval for all columns and all preterminal times -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


structure SmallODE (S T R : ℝ) (M : N → N → Scalar) : Prop where
  smooth : ∀ i j, Smooth (cyl S T R) (M i j)
  small : ∀ z ∈ cyl S T R, SmallPath (alongMat M z)

theorem SmallODE.restrict (g : SmallODE S T R M) (d : r ≤ R) : SmallODE S T r M :=
  ⟨fun i j => (g.smooth i j).restrict (smaller le_rfl d),
    fun _ e => g.small _ (smaller le_rfl d e)⟩

theorem alongMat_bound (f : ∀ i j, Smooth (cyl S T R) (M i j))
    (b : ∀ i j, Bdd (cyl S T R) (M i j) C) (c : 0 ≤ C) (p : z ∈ cyl S T R) :
    ‖alongMat M z‖ ≤ |sp 0 z| * C := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => ?_))
  rw [alongMat,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (along_bound (f i j) (b i j) c p) (abs_nonneg _)

theorem small_ode {k : ℕ} (v : 0 < R) (f : ∀ i j, Reg (cyl S T R) a k (M i j)) :
    ∃ r, 0 < r ∧ r ≤ R ∧ SmallODE S T r M := by
  obtain ⟨L,c,b⟩ := bdd_family (A:=fun k : N × N => M k.1 k.2)
    (fun k => (f _ _).b)
  let r := min R (1/(8*L))
  have d : r ≤ R := min_le_left _ _
  have e : r * (8*L) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 8*L)).mp (min_le_right _ _)
  refine ⟨r,by unfold r; positivity,d,fun i j =>
    (f i j).smooth.restrict (smaller le_rfl d),fun z p => ?_⟩
  have h := alongMat_bound (fun i j => (f i j).smooth) (fun i j => b (i,j)) c.le
    (smaller le_rfl d p)
  unfold SmallPath
  nlinarith [mul_le_mul_of_nonneg_right (sp_lt p 0).le c.le]

def evolve (M : N → N → Scalar) (v : VecPath) (z : Y) :=
  solution (alongMat M z) v

end Ricci5.Kummer.AxisChart
