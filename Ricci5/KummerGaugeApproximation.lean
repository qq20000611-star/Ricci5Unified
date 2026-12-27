import Ricci5.KummerSchauderApproximation
import Ricci5.KummerPatchUnweight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The horizontal correction estimate for pointwise limits of smooth
data satisfying the same pointwise and local Hölder tests. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder GaugeWeight Filter Topology

/-- The unweighted chart components retain the geometric decay on any
strictly smaller ball, with no loss in the exponent. -/
theorem BallSolution.physical {P : BackgroundScale} {patch : Resolved → SchauderPatch}
    {ν α δ M N K : ℝ} {u f : OneForm} (h : BallSolution P patch ν α δ M N u f)
    (lo : 0 < ν) (hn : 0 ≤ N) (hk : 0 < K) (y : Resolved)
    (comp : radiusAt P.a y ≤ K * (patch y).scale P) {r : ℝ} (hr : r < δ) :
    OnBall ((patch y).unweighted P u) (patch y).center r α
      (K^ν * N / (radiusAt P.a y)^ν) :=
  SchauderPatch.unweight (h.bound y r hr) hn lo (P.ha.trans_le (radius_lower P.ha y))
    hk (h.valid y).scale_pos comp

/-- The constants are uniform in the background, the approximation,
the index of the approximant, the choice of center, and the amplitude. -/
theorem cut_gauge_approximation {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D L : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < C ∧ 0 < D ∧ 0 < L ∧
      ∀ P : BackgroundScale, SmallScale P ε → ∃ patch : Resolved → SchauderPatch,
      ∀ {A : ℝ} {f : OneForm} (g : ℕ → Covector P),
        (∀ n, GaugeWeight.Source P ν α A (g n)) →
        (∀ (y : Resolved) (w : SurfaceTangent y),
          Tendsto (fun n => readForm (g n) y w) atTop (𝓝 (f y w))) →
        ∃ u : OneForm, BallSolution P patch ν α δ (C * (A * P.a^(ν+1)))
          (D * (A * P.a^(ν+1))) u f ∧
          ∀ y r, r < δ → OnBall ((patch y).unweighted P u) (patch y).center r α
            (L * (A * P.a^(ν+1)) / (radiusAt P.a y)^ν) := by
  obtain ⟨ε,δ,C,D,he,hd,_,hc,hD,H⟩ := cut_approximation lo hi ha hb
  obtain ⟨k,hk,up⟩ := SchauderPatch.uniform_scale hd
  obtain ⟨M,hm,src⟩ := source_bound lo hi ha hb
  refine ⟨min ε 1,δ,C*M,D*M,k^ν*(D*M),lt_min he one_pos,hd,
    mul_pos hc hm,mul_pos hD hm,by positivity,?_⟩
  intro P small
  have ha1 := (lt_min_iff.mp small.1).2.le
  obtain ⟨G,solve⟩ := H P ⟨(lt_min_iff.mp small.1).1,(lt_min_iff.mp small.2.1).1,
    (lt_min_iff.mp small.2.2).1⟩
  refine ⟨G.patch,?_⟩
  intro A f g test conv
  obtain ⟨u,h⟩ := solve (F:=M * (A * P.a^(ν+1))) (f:=f)
    ⟨g,fun n => src P ha1 (test n),conv⟩
  rw [← mul_assoc C M,← mul_assoc D M] at h
  refine ⟨u,h,?_⟩
  intro y r hr
  rw [mul_assoc (k^ν) (D*M)]
  have nn := mul_nonneg (test 0).nonneg (Real.rpow_nonneg P.ha.le (ν+1))
  exact h.physical lo (mul_nonneg (mul_pos hD hm).le nn) hk y (up P ha1 y _ (h.valid y)) hr

end Ricci5.Kummer.RealGeometry
