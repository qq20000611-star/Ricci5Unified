import Ricci5.KummerRoughInCharts
import Ricci5.KummerRoughLinear

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single linear solution operator for each sufficiently small
background, with estimates uniform as the cutoffs shrink. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩
local notation "L" => SmoothCcTensor.toL2

/-- The two inverse identities, symmetry for the intrinsic volume, and
the weighted estimate for every right hand side on the same background. -/
structure CutInverse (P : BackgroundScale) {ν α : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (C : ℝ) where
  solve : Covector P ≃ₗ[ℝ] Covector P
  right : ∀ f, rough P (solve f) = f
  left : ∀ u, solve (rough P u) = u
  symmetric : ∀ f g, ⟪L f,L (solve g)⟫_ℝ = ⟪L (solve f),L g⟫_ℝ
  estimate : ∀ f, supSize (geometry P) ν (readForm (solve f)) ≤
    C * sourceSize P lo ha hb (read_smooth f)

/-- The threshold and the constant are chosen before the scale and the source. -/
theorem cut_inverse {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ P : BackgroundScale, SmallScale P ε →
      Nonempty (CutInverse P lo ha hb C) := by
  obtain ⟨ε,C,he,hc,H⟩ := cut_solution lo hi ha hb
  refine ⟨ε,C,he,hc,?_⟩
  intro P hp
  have h : ∀ f : Covector P, ∃! u : Covector P, rough P u = f := by
    intro f
    obtain ⟨u,hu,uniq,_⟩ := H P hp f
    exact ⟨u,hu,uniq⟩
  refine ⟨⟨solutionOperator P h,solutionOperator_right P h,solutionOperator_left P h,
    solutionOperator_symmetric P h,?_⟩⟩
  intro f
  obtain ⟨u,_,uniq,bound⟩ := H P hp f
  rw [uniq _ (solutionOperator_right P h f)]
  exact bound

/-- A concrete nonempty family. Here the third smallness ratio is r^14,
so the same constant works throughout a punctured interval. -/
theorem cut_inverse_family {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      ∃ P : BackgroundScale, P.a = r^8 ∧ P.S = r^2 ∧ Nonempty (CutInverse P lo ha hb C) := by
  obtain ⟨ε,C,he,hc,H⟩ := cut_inverse lo hi ha hb
  obtain ⟨δ,hd,scales⟩ := small_background_scales
  refine ⟨min δ (min ε 1),C,lt_min hd (lt_min he one_pos),hc,?_⟩
  intro r hr
  obtain ⟨hrd,hr'⟩ := lt_min_iff.mp hr.2
  obtain ⟨hre,hr1⟩ := lt_min_iff.mp hr'
  obtain ⟨P,h₁,h₂⟩ := scales r ⟨hr.1,hrd⟩
  have bound (k : ℕ) (hk : 1 ≤ k) : r^k < ε := by
    have h := pow_le_pow_of_le_one hr.1.le hr1.le hk
    rw [pow_one] at h
    exact h.trans_lt hre
  refine ⟨P,h₁,h₂,H P ?_⟩
  have ratio : (r^8)^2 / r^2 = r^14 := by
    apply (div_eq_iff (sq_pos_of_pos hr.1).ne').mpr
    ring
  unfold SmallScale
  rw [h₁,h₂,ratio]
  exact ⟨bound _ (by decide),bound _ (by decide),bound _ (by decide)⟩

namespace CutInverse
variable {P : BackgroundScale} {ν α C : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}
  (G : CutInverse P lo ha hb C)

theorem unique (u f : Covector P) : rough P u = f ↔ u = G.solve f := by
  constructor
  · intro h
    rw [← h,G.left]
  · intro h
    rw [h,G.right]

theorem local_equations (f : Covector P) :
    Equation P (readForm (G.solve f)) (readForm f) := by
  have e := rough_in_charts P (G.solve f)
  rw [G.right] at e
  exact e

theorem stability (f g : Covector P) :
    supSize (geometry P) ν (readForm (G.solve f - G.solve g)) ≤
      C * sourceSize P lo ha hb (read_smooth (f-g)) := by
  rw [← map_sub]
  exact G.estimate (f-g)

/-- A directly computable residual estimate for an arbitrary smooth trial form. -/
theorem residual (u f : Covector P) :
    supSize (geometry P) ν (readForm (u - G.solve f)) ≤
      C * sourceSize P lo ha hb (read_smooth (rough P u - f)) := by
  simpa only [G.left] using G.stability (rough P u) f

/-- The same inverse acts on every finite linear combination of sources. -/
theorem combination {ι : Type*} [Fintype ι] (a : ι → ℝ) (f : ι → Covector P) :
    rough P (∑ i, a i • G.solve (f i)) = ∑ i, a i • f i := by
  rw [G.unique]
  simp only [map_sum,map_smul]

end CutInverse
end Ricci5.Kummer.RealGeometry
