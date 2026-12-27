import Ricci5.KummerTestDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Solve the chart equation using the physical source norm. On each fixed
background there is a bounded solution operator on the entire source space.
Its restriction to the closure of smooth sources has a bound independent
of the small background, even when measured in the original exponent. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

open Localize
variable {P : BackgroundScale} {ν α β δ C D F : ℝ} {lo : 0 < ν}
  {ha : 0 < α} {hb : α < 1}

namespace ExtendedInverse
variable (L : ExtendedInverse P lo ha hb δ C D) (cov : TestCover P)

def tested : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ :=
  L.solver.comp (ApproxSource.equivalence cov lo ha hb).symm.toContinuousLinearMap

theorem tested_iff (f : TestSource P ν α) (u : WeightedC2 P L.patch ν α δ) :
    ChartSolution P L.patch ν δ (WeightedC2.toForm u) (TestSource.toForm f) ↔
      u = L.tested cov f := by
  rw [← ApproxSource.symm_apply cov lo ha hb f,L.solver_iff]
  rfl

theorem tested_injective : Injective (L.tested cov) :=
  L.solver_injective.comp (ApproxSource.equivalence cov lo ha hb).symm.injective

theorem tested_smooth (v : Covector P) :
    WeightedC2.toForm (L.tested cov (TestSource.ofSmooth lo ha hb v)) =
      readForm (L.solve v) := by
  have eq : (ApproxSource.equivalence cov lo ha hb).symm (TestSource.ofSmooth lo ha hb v) =
      ApproxSource.ofSmooth lo ha hb v :=
    (ApproxSource.equivalence cov lo ha hb).symm_apply_apply _
  rw [tested,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,eq,L.solver_smooth]

theorem tested_of_mem {f : TestSource P ν α} (h : f ∈ TestSource.smoothClosure P lo ha hb) :
    BallSolution P L.patch ν α δ (C * ‖f‖) (D * ‖f‖)
      (WeightedC2.toForm (L.tested cov f)) (TestSource.toForm f) := by
  have v := L.solves ((ApproxSource.equivalence cov lo ha hb).symm f)
  rw [TestSource.norm_eq_of_mem cov h,ApproxSource.symm_apply] at v
  exact v

theorem tested_bound (hc : 0 < C) {f : TestSource P ν α}
    (h : f ∈ TestSource.smoothClosure P lo ha hb) :
    ‖L.tested cov f‖ ≤ max C D * ‖f‖ := by
  have H := L.solver.le_of_opNorm_le (L.solver_bound hc)
    ((ApproxSource.equivalence cov lo ha hb).symm f)
  rw [TestSource.norm_eq_of_mem cov h] at H
  exact H

/- Arbitrary higher local regularity suffices. Its norm does not appear. -/
include cov in
theorem raw_bound (hc : 0 < C) (hD : 0 < D) {u f : OneForm}
    (h : TestBound P ν α F f) (hab : α < β) (hb' : β < 1) (reg : LocallyHolder f β)
    (hu : ChartSolution P L.patch ν δ u f) :
    BallSolution P L.patch ν α δ (C*F) (D*F) u f := by
  let a := TestSource.ofBound h
  have mem : a ∈ TestSource.smoothClosure P lo ha hb :=
    TestSource.mem_of_holder lo ha hab hb' reg
  have v := L.tested_of_mem cov mem
  have e := hu.unique v.classical L.positive
  rw [e]
  have le := TestSource.ofBound_norm_le h
  exact ⟨fun y => (v.sup y).trans (mul_le_mul_of_nonneg_left le hc.le),
    v.valid,fun y r hr => Schauder.SecondOrder.OnBall.mono (v.bound y r hr)
      (Subset.refl _) (mul_le_mul_of_nonneg_left le hD.le),v.equation⟩

theorem lower_bound (hc : 0 < C) (hab : α < β) (hb' : β < 1) :
    ‖(L.tested cov).comp (TestSource.lower P ν ha hab)‖ ≤ 2 * max C D := by
  have nn := hc.le.trans (le_max_left C D)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) nn)
  intro f
  rw [ContinuousLinearMap.comp_apply,mul_comm (2:ℝ),mul_assoc]
  exact (L.tested_bound cov hc (TestSource.lower_mem cov lo ha hab hb' f)).trans
    (mul_le_mul_of_nonneg_left (TestSource.lower_norm_le ha hab f) nn)

end ExtendedInverse

/-- The same charts and constants work simultaneously for all higher
exponents strictly below one. The choice of data follows the geometry. -/
theorem cut_test_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
    ∀ P : BackgroundScale, SmallScale P ε →
    ∃ (cov : TestCover P) (L : ExtendedInverse P lo ha hb δ C D),
      (∀ f : TestSource P ν α, ∃! u, ChartSolution P L.patch ν δ u (TestSource.toForm f)) ∧
      (∀ {F : ℝ} {u f : OneForm}, TestBound P ν α F f →
        ∀ {β : ℝ}, α < β → β < 1 → LocallyHolder f β → ChartSolution P L.patch ν δ u f →
          BallSolution P L.patch ν α δ (C*F) (D*F) u f) ∧
      ∀ {β : ℝ} (hab : α < β), β < 1 →
        ‖(L.tested cov).comp (TestSource.lower P ν ha hab)‖ ≤ 2 * max C D := by
  obtain ⟨ε,d,c,k,he,hd,h1,hc,hk,H⟩ := cut_extended_inverse lo hi ha hb
  obtain ⟨s,hs,A⟩ := small_test_cover
  refine ⟨min ε s,d,c,k,lt_min he hs,hd,h1,hc,hk,?_⟩
  intro Q small
  obtain ⟨L⟩ := H Q ⟨(lt_min_iff.mp small.1).1,(lt_min_iff.mp small.2.1).1,
    (lt_min_iff.mp small.2.2).1⟩
  have cov := A Q ⟨(lt_min_iff.mp small.1).2,(lt_min_iff.mp small.2.1).2,
    (lt_min_iff.mp small.2.2).2⟩
  refine ⟨cov,L,?_,fun {_ _ _} h {_} hab hb' reg hu => L.raw_bound cov hc hk h hab hb' reg hu,
    fun hab hb' => L.lower_bound cov hc hab hb'⟩
  intro f
  have h := (L.tested_iff cov f (L.tested cov f)).mpr rfl
  exact ⟨_,h,fun _ hu => hu.unique h hd⟩

end Ricci5.Kummer.RealGeometry
