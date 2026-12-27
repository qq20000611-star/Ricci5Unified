import Ricci5.KummerTestComplete
import Ricci5.KummerSourceCover
import Ricci5.KummerHolderInverse
import Mathlib.Analysis.Normed.Operator.Banach

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On a fixed small background, the space defined by the source tests
and the space defined by bounded smooth approximation have exactly the
same elements. The inverse bound from the open mapping theorem can depend
on the background. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

open Localize
variable {P : BackgroundScale} {ν α F : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}
    {u : OneForm}

theorem TestCover.holder_iff (cov : TestCover P) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    LocallyHolder u α ↔ ∃ F, TestBound P ν α F u := by
  constructor
  · intro h
    obtain ⟨B,b⟩ := h.bounded P lo ha hb
    exact ⟨B,b.tests⟩
  · rintro ⟨_,h⟩
    exact cov.locallyHolder ha hb h.charts

namespace ApproxSource

def tests (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ApproxSource P lo ha hb →L[ℝ] TestSource P ν α :=
  let M : ApproxSource P lo ha hb →ₗ[ℝ] TestSource P ν α := {
    toFun a := TestSource.ofBound ⟨norm_nonneg a,a.weight,a.charts⟩
    map_add' a b := by
      apply TestSource.toForm_injective P ν α
      rw [map_add TestSource.toForm]
      exact map_add toForm a b
    map_smul' t a := by
      apply TestSource.toForm_injective P ν α
      rw [RingHom.id_apply,map_smul TestSource.toForm]
      exact map_smul toForm t a }
  M.mkContinuous 1 fun a => by
    rw [one_mul]
    exact TestSource.ofBound_norm_le (F:=‖a‖) ⟨norm_nonneg a,a.weight,a.charts⟩

@[simp] theorem tests_apply (a : ApproxSource P lo ha hb) :
    TestSource.toForm (tests P lo ha hb a) = toForm a := rfl

theorem tests_norm (a : ApproxSource P lo ha hb) : ‖tests P lo ha hb a‖ ≤ ‖a‖ :=
  (TestSource.norm_le_iff _).mpr ⟨norm_nonneg a,a.weight,a.charts⟩

theorem tests_bijective (cov : TestCover P) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    Bijective (tests P lo ha hb) := by
  constructor
  · intro a b e
    exact toForm_injective P lo ha hb (congrArg TestSource.toForm e)
  · intro f
    obtain ⟨a,e,_⟩ := (cov.locallyHolder ha hb f.charts).lift P lo ha hb
    exact ⟨a,TestSource.toForm_injective P ν α e⟩

def equivalence (cov : TestCover P) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ApproxSource P lo ha hb ≃L[ℝ] TestSource P ν α :=
  ContinuousLinearEquiv.ofBijective (tests P lo ha hb)
    (LinearMap.ker_eq_bot.mpr (tests_bijective cov lo ha hb).1)
    (LinearMap.range_eq_top.mpr (tests_bijective cov lo ha hb).2)

@[simp] theorem equiv_apply (cov : TestCover P) (a : ApproxSource P lo ha hb) :
    TestSource.toForm (equivalence cov lo ha hb a) = toForm a := rfl

@[simp] theorem symm_apply (cov : TestCover P) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (f : TestSource P ν α) :
    toForm ((equivalence cov lo ha hb).symm f) = TestSource.toForm f := by
  rw [← equiv_apply cov,ContinuousLinearEquiv.apply_symm_apply]

end ApproxSource

/-- A single approximation bound for all unit data on this background.
The bound is chosen before the data. -/
theorem TestCover.bounded_approximation (cov : TestCover P) (lo : 0 < ν) (ha : 0 < α)
    (hb : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : OneForm} {F : ℝ}, TestBound P ν α F f →
      BoundedApproximation P lo ha hb (K * F) f := by
  let T := (ApproxSource.equivalence cov lo ha hb).symm
  let K := ‖T.toContinuousLinearMap‖ + 1
  refine ⟨K,by unfold K; positivity,?_⟩
  intro f B h
  let g := TestSource.ofBound h
  have e : ApproxSource.toForm (T g) = f := ApproxSource.symm_apply cov lo ha hb g
  rcases h.nonneg.eq_or_lt with z | pos
  · have zg : g = 0 := norm_le_zero_iff.mp ((TestSource.ofBound_norm_le h).trans z.ge)
    rw [zg,map_zero,map_zero] at e
    rw [← z,mul_zero,← e]
    exact BoundedApproximation.zero P lo ha hb
  rw [← e]
  apply ApproxSource.approx
  exact (T.toContinuousLinearMap.le_opNorm g).trans_lt
    ((mul_le_mul_of_nonneg_left (TestSource.ofBound_norm_le h) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one _) pos))

end Ricci5.Kummer.RealGeometry
