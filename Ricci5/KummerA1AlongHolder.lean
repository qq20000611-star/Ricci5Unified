import Ricci5.KummerA1UniformPaths

/-! # Hölder continuity of the coefficient paths and the full solution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


theorem uniform_along {n : ℕ} (v : Reg (cyl S T R) a n F) :
    UniformC (cyl S T R) a (along F) := by
  obtain ⟨C,c,q⟩ := v.b
  obtain ⟨L,l,m⟩ := v.h
  refine ⟨⟨C,c,fun _ e => along_bound v.smooth q c.le e⟩,
    L,l,fun z e y d h t j => ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  rw [ContinuousMap.sub_apply,along_eq v.smooth d,along_eq v.smooth e,Real.norm_eq_abs]
  exact m (run_in e s.prop) (run_in d s.prop) t (run_near j s.prop)

theorem uniform_vec {n : ℕ} (v : ∀ i, Reg (cyl S T R) a n (V i)) :
    UniformC (cyl S T R) a (alongVec V) := UniformC.pi (fun i => uniform_along (v i))

theorem uniform_mat {n : ℕ} (p : Fraction a) (v : ∀ i j, Reg (cyl S T R) a n (M i j)) :
    UniformC (cyl S T R) a (alongMat M) :=
  UniformC.pi (fun i => UniformC.pi (fun j =>
    (uniform_along (v i j)).scalar (sp_reg S T R p 0 0).c))

theorem SmallODE.paths_holder (h : SmallODE S T R M) (m : UniformC (cyl S T R) a (alongMat M))
    (v : UniformC (cyl S T R) a (alongVec V)) : UniformC (cyl S T R) a (paths M V) := by
  obtain ⟨C,c,b⟩ := v.b
  obtain ⟨A,l,d⟩ := m.h
  obtain ⟨B,q,f⟩ := v.h
  have r : ∀ z ∈ cyl S T R, ‖paths M V z‖ ≤ 2*C :=
    fun z e => ((h.small _ e).bound _).trans (mul_le_mul_of_nonneg_left (b z e) zero_le_two)
  refine ⟨⟨_,by positivity,r⟩,2*(B+4*A*(2*C)),by positivity,fun z x y g u w t => ?_⟩
  refine ((h.small _ g).difference (h.small _ x) (alongVec V y) (alongVec V z)).trans ?_
  have k := mul_le_mul (mul_le_mul_of_nonneg_left (d z x y g u w t) (by norm_num : (0:ℝ) ≤ 4))
    (r z x) (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add (f z x y g u w t) k) zero_le_two).trans_eq
    (by ring)

end Ricci5.Kummer.AxisChart
