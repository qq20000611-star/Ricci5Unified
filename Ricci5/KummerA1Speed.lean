import Ricci5.KummerA1Chain

/-! # A quantitative Lipschitz estimate for the position of a moving chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

def Speed (D : Set Y) (φ : Position) :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, ∀ y ∈ D,
    ‖φ y - φ z‖ ≤ C * (‖y.2-z.2‖ + |y.1-z.1|)

theorem norm_by_parts {x : E} {C : ℝ} (h : ∀ i : Ix, |x i| ≤ C) : ‖x‖ ≤ 5*C := by
  have g (i : Ix) : ‖x i • e i‖ ≤ C := by
    rw [norm_smul,norm_e,mul_one,Real.norm_eq_abs]; exact h i
  apply le_trans _ (show ∑ _ : Ix, C ≤ 5*C by simp [Ix])
  exact (congrArg norm (expand x).symm).trans_le
    ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => g _)))

variable {φ : Position} {D : Set Y} {a : ℝ} {F : Scalar}

theorem raw_speed (v : Convex ℝ D) (f : Smooth D F) (s : ∀ i, B D (X i F)) (d : B D (Dt F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, ∀ y ∈ D,
      |F y-F z| ≤ C * (‖y.2-z.2‖ + |y.1-z.1|) := by
  obtain ⟨A,b,g⟩ := bdd_family s
  obtain ⟨M,m,t⟩ := d
  refine ⟨M+5*A,by positivity,fun z x y l => ?_⟩
  apply f.mean v x l
  intro u p
  have e := path_in v x l p
  rw [total_diff,Prod.fst_sub,Prod.snd_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,←spatial_diff]
  have j := spatial_bound (fun i => g i _ e) (y.2-z.2)
  nlinarith [t _ e,norm_nonneg (y.2-z.2),abs_nonneg (y.1-z.1),
    mul_le_mul_of_nonneg_left (t _ e) (abs_nonneg (y.1-z.1))]

theorem field_speed (v : Convex ℝ D) (f : Reg D a 2 F) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, ∀ y ∈ D,
      |F y-F z| ≤ C * (‖y.2-z.2‖ + |y.1-z.1|) :=
  raw_speed v f.smooth (fun i => (f.dx i).b) f.dt.b

theorem speed (v : Convex ℝ D) (f : ∀ i, Reg D a 2 (part φ i)) : Speed D φ := by
  let P := fun i C => ∀ z ∈ D, ∀ y ∈ D,
    |part φ i y-part φ i z| ≤ C * (‖y.2-z.2‖ + |y.1-z.1|)
  have h (i) : ∃ C, P i C := (field_speed v (f i)).imp fun _ p => p.2
  obtain ⟨C,c,l⟩ := finite_constant (p:=P) (fun _ _ _ h j z x y u => (h z x y u).trans
    (mul_le_mul_of_nonneg_right j (by positivity))) h
  refine ⟨5*C,by positivity,fun z x y u => ?_⟩
  rw [mul_assoc]; exact norm_by_parts (fun i => l i z x y u)

end Ricci5.Kummer.AxisChart
