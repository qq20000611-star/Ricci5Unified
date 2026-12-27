import Ricci5.KummerA1ODEUnique

/-! # Uniform Hölder bounds for vector-valued families -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


structure UniformC {E : Type} [NormedAddCommGroup E] (D : Set Y) (a : ℝ)
    (f : Y → E) : Prop where
  b : ∃ M, 0 < M ∧ ∀ z ∈ D, ‖f z‖ ≤ M
  h : ∃ M, 0 < M ∧ ∀ z ∈ D, ∀ y ∈ D, ∀ l, 0 < l → Near z y l → ‖f y-f z‖ ≤ M*l^a

variable {D : Set Y} {E : Type} [NormedAddCommGroup E] {f : Y → E}

theorem UniformC.pi {ι : Type} [Fintype ι] {g : ι → Y → E} (h : ∀ i, UniformC D a (g i)) :
    UniformC D a (fun z i => g i z) := by
  constructor
  · obtain ⟨C,c,j⟩ := finite_constant (p:=fun i M => ∀ z ∈ D, ‖g i z‖ ≤ M)
      (fun _ _ _ v p _ e => (v _ e).trans p) (fun i => (h i).b.imp fun _ p => p.2)
    exact ⟨C,c,fun z e => (pi_norm_le_iff_of_nonneg c.le).mpr fun i => j i z e⟩
  obtain ⟨C,c,j⟩ := finite_constant (p:=fun i M =>
    ∀ z ∈ D, ∀ y ∈ D, ∀ l, 0 < l → Near z y l → ‖g i y-g i z‖ ≤ M*l^a)
    (fun _ _ _ v p _ e _ d _ b k => (v _ e _ d _ b k).trans
      (mul_le_mul_of_nonneg_right p (by positivity))) (fun i => (h i).h.imp fun _ p => p.2)
  exact ⟨C,c,fun z e y d l b k => (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i => j i z e y d l b k⟩

theorem UniformC.scalar [NormedSpace ℝ E] (v : UniformC D a f) (b : C0 D a F) :
    UniformC D a (fun z => F z • f z) := by
  obtain ⟨A,h,q⟩ := v.b
  obtain ⟨L,l,m⟩ := v.h
  obtain ⟨B,g,w⟩ := b.b
  obtain ⟨C,c,o⟩ := b.h
  constructor
  · refine ⟨B*A,by positivity,fun z e => ?_⟩
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (w _ e) (q _ e) (norm_nonneg _) g.le
  refine ⟨B*L+C*A,by positivity,fun z e y d r t k => ?_⟩
  rw [show F y • f y - F z • f z =
      F y • (f y-f z) + (F y-F z) • f z by rw [smul_sub,sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul (w y d) (m _ e _ d r t k) (norm_nonneg _) g.le)
    (mul_le_mul (o e d t k) (q _ e) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

end Ricci5.Kummer.AxisChart
