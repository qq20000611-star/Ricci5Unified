import Ricci5.KummerTestDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! One smooth approximation sequence serves both Hölder exponents.
Pass to a tail for the quantitative lower-exponent bound and keep
the original upper-exponent bound on the same tail. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α β : ℝ}

theorem TestCover.limit_smoothing (cov : TestCover P) (lo : 0 < ν)
    (ha : 0 < α) (hab : α < β) (hb : β < 1) {F : ℝ} {f : OneForm}
    (h : TestBound P ν β F f) :
    ∃ (g : ℕ → Covector P) (M : ℝ), 0 < M ∧
      (∀ n, sourceSize P lo ha (hab.trans hb) (read_smooth (g n)) ≤ 3*F) ∧
      (∀ n, sourceSize P lo (ha.trans hab) hb (read_smooth (g n)) ≤ M) ∧
      ∀ y : Resolved, ∀ X : SurfaceTangent y,
        Tendsto (fun j => readForm (g j) y X) atTop (𝓝 (f y X)) := by
  rcases h.nonneg.eq_or_lt with z | pos
  · subst F
    have e : f = 0 := (weight_zero_iff P _ _).mp h.weight
    refine ⟨fun _ => 0,1,one_pos,fun _ => ?_,fun _ => ?_,fun y X => ?_⟩
    · rw [mul_zero]
      exact ((sourceSize_zero_iff lo ha (hab.trans hb) (0 : Covector P)).mpr rfl).le
    · exact ((sourceSize_zero_iff lo (ha.trans hab) hb (0 : Covector P)).mpr rfl).le.trans zero_le_one
    · rw [e]
      simp only [read_zero]
      exact tendsto_const_nhds
  obtain ⟨D⟩ := (cov.locallyHolder (ha.trans hab) hb h.charts).smoothing (ha.trans hab)
  obtain ⟨B,hB,high,_⟩ := D.approximation P lo (ha.trans hab) hb
  let a := TestSource.ofBound (h.lower ha hab)
  have small : ‖a‖ < 3*F :=
    (TestSource.ofBound_norm_le (h.lower ha hab)).trans_lt (by linarith)
  have conv := TestSource.smoothing_tendsto lo ha hab hb a D
  obtain ⟨N,hN⟩ := eventually_atTop.mp (conv.norm.eventually_lt_const small)
  refine ⟨fun n => D.covector P (n+N),B+1,by positivity,fun n => ?_,
    fun n => (high (n+N)).trans (lt_add_one _).le,fun y X => ?_⟩
  · have low := (hN (n+N) (Nat.le_add_left _ _)).le
    rw [TestSource.norm_ofSmooth] at low
    exact low
  · exact (D.tendsto_covector P y X).comp (tendsto_add_atTop_nat N)

end Ricci5.Kummer.RealGeometry
