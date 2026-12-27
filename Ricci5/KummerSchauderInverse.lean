import Ricci5.KummerCutInverse
import Ricci5.KummerSchauderCover
import Ricci5.KummerSchauderNormalization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Weighted C^(2,α) chart bounds, with a choice of charts made
simultaneously for all smooth data on the cutoff background. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α δ C D : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

/-- A smooth two-sided inverse with a common system of rescaled balls.
C bounds the weighted supremum and D the local second-order tests. -/
structure SchauderInverse (P : BackgroundScale) {ν α : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (δ C D : ℝ) extends CutInverse P lo ha hb C where
  patch : Resolved → SchauderPatch
  valid : ∀ y, (patch y).valid P y δ
  second : ∀ y f, (patch y).estimate P ν α δ
    (D * sourceSize P lo ha hb (read_smooth f)) (readForm (solve f))

/-- Restore the scale of the original data, also when the source is zero. -/
theorem CutInverse.second_of_unit (G : CutInverse P lo ha hb C) (hc : 0 < C)
    {A : SchauderPatch} (good : A.unitEstimate P ν α δ) (f : Covector P) :
    A.estimate P ν α δ ((max 1 C * δ⁻¹) * sourceSize P lo ha hb (read_smooth f))
      (readForm (G.solve f)) := by
  obtain ⟨v,w,h,eq⟩ := normalize_solution lo ha hb hc (G.local_equations f)
    (read_smooth (G.solve f)) (read_smooth f) (G.estimate f)
  let S := sourceSize P lo ha hb (read_smooth f)
  have nn : 0 ≤ max 1 C * S :=
    mul_nonneg (hc.le.trans (le_max_right _ _)) (sourceSize_nonneg _ _ _ _ _)
  have b := good v w h
  unfold SchauderPatch.estimate at b ⊢
  rw [eq, SchauderPatch.read_smul, mul_right_comm (max 1 C) δ⁻¹]
  simpa only [abs_of_nonneg nn] using b.smul (max 1 C * S)

/-- The constants and radius precede the choice of the background,
the point, and the source. No input about a limiting solution is required. -/
theorem cut_schauder_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P ε →
        Nonempty (SchauderInverse P lo ha hb δ C D) := by
  obtain ⟨ε,C,he,hc,H⟩ := cut_inverse lo hi ha hb
  obtain ⟨δ,hd,h1,cover⟩ := uniform_cover ha hb lo
  refine ⟨min ε δ,δ,C,max 1 C * δ⁻¹,lt_min he hd,hd,h1,hc,by positivity,?_⟩
  intro P small
  obtain ⟨G⟩ := H P ⟨(lt_min_iff.mp small.1).1,(lt_min_iff.mp small.2.1).1,
    (lt_min_iff.mp small.2.2).1⟩
  choose patch valid bound using cover P ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  exact ⟨⟨G,patch,valid,fun y => G.second_of_unit hc (bound y)⟩⟩

namespace SchauderInverse
variable (G : SchauderInverse P lo ha hb δ C D)

/-- Apply the estimate directly to any smooth form using its rough Laplacian. -/
theorem apriori (y : Resolved) (u : Covector P) :
    (G.patch y).estimate P ν α δ (D * sourceSize P lo ha hb (read_smooth (rough P u)))
      (readForm u) := by
  simpa only [G.left] using G.second y (rough P u)

theorem stability (y : Resolved) (f g : Covector P) :
    (G.patch y).estimate P ν α δ (D * sourceSize P lo ha hb (read_smooth (f-g)))
      (readForm (G.solve f - G.solve g)) := by
  rw [← map_sub]
  exact G.second y (f-g)

/-- The error of a trial form on the same balls is bounded by its residual. -/
theorem residual (y : Resolved) (u f : Covector P) :
    (G.patch y).estimate P ν α δ
      (D * sourceSize P lo ha hb (read_smooth (rough P u - f)))
      (readForm (u - G.solve f)) := by
  simpa only [G.left] using G.stability y (rough P u) f

end SchauderInverse
end Ricci5.Kummer.RealGeometry
