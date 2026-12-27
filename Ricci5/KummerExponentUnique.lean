import Ricci5.KummerWholeSequence
import Ricci5.KummerApproximationAlgebra
import Ricci5.KummerSourceInclusion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The classical solution on the fixed background is independent
of the chosen inverse and scale charts. A common smooth approximation
also compares solutions obtained at different Hölder exponents. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν ν' α β δ C D δ' C' D' F F' : ℝ}
    {lo : 0 < ν} {lo' : 0 < ν'} {ha : 0 < α} {hb : α < 1}
    {ha' : 0 < β} {hb' : β < 1} {f u v : OneForm}

theorem sourceSize_lower (lo : 0 < ν) (ha : 0 < α) (hab : α < β) (hb : β < 1)
    (g : Covector P) :
    sourceSize P lo ha (hab.trans hb) (read_smooth g) ≤
      2 * sourceSize P lo (ha.trans hab) hb (read_smooth g) := by
  apply (sourceSize_tests lo ha (hab.trans hb) g).mpr
  exact TestBound.lower ((sourceSize_tests lo (ha.trans hab) hb g).mp le_rfl) ha hab

namespace SchauderInverse

/-- One approximation bounded in both norms suffices. Each inverse
acts on the same smooth covectors, so the two sequences coincide. -/
theorem unique_of_common (G : SchauderInverse P lo ha hb δ C D)
    (J : SchauderInverse P lo' ha' hb' δ' C' D')
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D)
    (hd' : 0 < δ') (hc' : 0 < C') (hD' : 0 < D') {g : ℕ → Covector P}
    (b : ∀ n, sourceSize P lo ha hb (read_smooth (g n)) ≤ F)
    (b' : ∀ n, sourceSize P lo' ha' hb' (read_smooth (g n)) ≤ F')
    (lim : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => readForm (g n) y w) atTop (𝓝 (f y w)))
    (hu : ChartSolution P G.patch ν δ u f)
    (hv : ChartSolution P J.patch ν' δ' v f) : u = v := by
  have same : J.solve = G.solve := by
    apply LinearEquiv.ext
    intro t
    exact (G.toCutInverse.unique _ _).mp (J.right t)
  funext y
  apply ContinuousLinearMap.ext
  intro w
  have left := G.tendsto_solution hd hc hD b lim hu y w
  have right := J.tendsto_solution hd' hc' hD' b' lim hv y w
  rw [same] at right
  exact tendsto_nhds_unique left right

/-- A bounded approximation at the higher exponent works at both
exponents. The covers and ball radii can be chosen independently. -/
theorem unique_exponent (G : SchauderInverse P lo ha hb δ C D)
    (J : SchauderInverse P lo ha' hb' δ' C' D') (hab : α < β)
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D)
    (hd' : 0 < δ') (hc' : 0 < C') (hD' : 0 < D')
    (a : BoundedApproximation P lo ha' hb' F f)
    (hu : ChartSolution P G.patch ν δ u f)
    (hv : ChartSolution P J.patch ν δ' v f) : u = v := by
  obtain ⟨g,b,lim⟩ := a
  have low (n : ℕ) : sourceSize P lo ha hb (read_smooth (g n)) ≤ 2*F :=
    (sourceSize_lower lo ha hab hb' (g n)).trans
      (mul_le_mul_of_nonneg_left (b n) (by norm_num))
  exact G.unique_of_common J hd hc hD hd' hc' hD' low b lim hu hv

/-- For the same exponent there is no loss in the approximation bound. -/
theorem unique_cover (G : SchauderInverse P lo ha hb δ C D)
    (J : SchauderInverse P lo ha hb δ' C' D')
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D)
    (hd' : 0 < δ') (hc' : 0 < C') (hD' : 0 < D')
    (a : BoundedApproximation P lo ha hb F f)
    (hu : ChartSolution P G.patch ν δ u f)
    (hv : ChartSolution P J.patch ν δ' v f) : u = v := by
  obtain ⟨g,b,lim⟩ := a
  exact G.unique_of_common J hd hc hD hd' hc' hD' b b lim hu hv

end SchauderInverse
end Ricci5.Kummer.RealGeometry
