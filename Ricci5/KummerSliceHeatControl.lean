import Ricci5.KummerSliceHeatScale

/-! # Square control by a linear relation without a uniqueness hypothesis on the unconstrained problem -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {A R : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup R] [Module ℝ R]
  {P : A → R → Prop}

theorem select_linear (add : ∀ {x y u v}, P x u → P y v → P (x+y) (u+v))
    (scale : ∀ {x u}, P x u → ∀ r : ℝ, P (r • x) (r • u)) (exists_solve : ∀ x, ∃ u, P x u) :
    ∃ L : A →ₗ[ℝ] R, ∀ x, P x (L x) := by
  obtain ⟨v,q⟩ := exists_solve 0
  let W : Submodule ℝ (A × R) := {
    carrier := {x | P x.1 x.2}
    zero_mem' := by simpa using! scale q 0
    add_mem' := fun h k => add h k
    smul_mem' := fun r _ h => scale h r }
  let π := (LinearMap.fst ℝ A R).domRestrict W
  have s : Function.Surjective π := by
    intro x
    obtain ⟨u,h⟩ := exists_solve x
    exact ⟨⟨(x,u),h⟩,rfl⟩
  obtain ⟨L,g⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  refine ⟨((LinearMap.snd ℝ A R).domRestrict W).comp L,fun x => ?_⟩
  have e : (L x).val.1 = x := DFunLike.congr_fun g x
  have l : P (L x).val.1 (L x).val.2 := (L x).property
  rw [e] at l
  exact l

variable {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

theorem adjust (read : R →ₗ[ℝ] D) {P : D → R → Prop}
    (add : ∀ {x y u v}, P x u → P y v → P (x+y) (u+v))
    (scale : ∀ {x u}, P x u → ∀ r : ℝ, P (r • x) (r • u))
    (solve : ∀ x, ∃ u, P x u)
    (rigid : ∀ x u, P x u → read u = 0 → x = 0) :
    ∃ L : D →ₗ[ℝ] R, (∀ x, P x (L x)) ∧ Function.Bijective (read.comp L) := by
  obtain ⟨L,h⟩ := select_linear add scale solve
  have j : Function.Injective (read.comp L) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x => rigid x _ (h x))
  exact ⟨L,h,j,LinearMap.surjective_of_injective j⟩

end Ricci5.SliceHeat
