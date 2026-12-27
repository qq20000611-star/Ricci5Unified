import Ricci5.KummerSchauderInverse
import Ricci5.KummerPatchUnweight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, lines 563 and 573. The chart scale is comparable to the geometric
radius at the center. Remove its weight in the full Schauder estimate. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder GaugeWeight

/-- Rescaled components, without the additional weight λ^ν. -/
def PhysicalBound (P : BackgroundScale) (A : SchauderPatch) (y : Resolved)
    (ν α δ B : ℝ) (u : Covector P) : Prop :=
  OnBall (A.unweighted P (readForm u)) A.center δ α (B / (radiusAt P.a y)^ν)

/-- All tests are on the same patches. In particular, the source bound
for the horizontal correction gives the factor a^(ν+1) also for the
oscillation of second derivatives in scaled coordinates. -/
theorem cut_physical_schauder {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D K B L : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      0 < K ∧ 0 < B ∧ 0 < L ∧ ∀ P : BackgroundScale, SmallScale P ε →
      ∃ G : SchauderInverse P lo ha hb δ C D, ∀ y : Resolved,
        (radiusAt P.a y ≤ K * (G.patch y).scale P ∧
          (G.patch y).scale P ≤ K * radiusAt P.a y) ∧
        (∀ f, PhysicalBound P (G.patch y) y ν α δ
          (B * sourceSize P lo ha hb (read_smooth f)) (G.solve f)) ∧
        (∀ u f, PhysicalBound P (G.patch y) y ν α δ
          (B * sourceSize P lo ha hb (read_smooth (rough P u - f))) (u - G.solve f)) ∧
        ∀ {A : ℝ} {f : Covector P}, GaugeWeight.Source P ν α A f →
          PhysicalBound P (G.patch y) y ν α δ (L * (A * P.a^(ν+1))) (G.solve f) := by
  obtain ⟨ε,δ,C,D,he,hd,h1,hc,hD,H⟩ := cut_schauder_inverse lo hi ha hb
  obtain ⟨k,hk,up⟩ := SchauderPatch.uniform_scale hd
  obtain ⟨j,hj,dn⟩ := SchauderPatch.uniform_radius hd
  obtain ⟨M,hm,src⟩ := source_bound lo hi ha hb
  let B := k^ν * D
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hk _) hD
  refine ⟨min ε 1,δ,C,D,max k j,B,B*M,lt_min he one_pos,hd,h1,hc,hD,
    hk.trans_le (le_max_left _ _),hB,mul_pos hB hm,?_⟩
  intro P small
  have ha1 := (lt_min_iff.mp small.1).2.le
  obtain ⟨G⟩ := H P ⟨(lt_min_iff.mp small.1).1,(lt_min_iff.mp small.2.1).1,
    (lt_min_iff.mp small.2.2).1⟩
  refine ⟨G,?_⟩
  intro y
  have val := G.valid y
  have comp := up P ha1 y _ val
  have hs := P.ha.trans_le (radius_lower P.ha y)
  have bound (u f : Covector P) (h : (G.patch y).estimate P ν α δ
      (D * sourceSize P lo ha hb (read_smooth f)) (readForm u)) :
      PhysicalBound P (G.patch y) y ν α δ
        (B * sourceSize P lo ha hb (read_smooth f)) u := by
    unfold PhysicalBound B
    rw [mul_assoc]
    exact SchauderPatch.unweight h (mul_nonneg hD.le (sourceSize_nonneg _ _ _ _ _))
      lo hs hk val.scale_pos comp
  refine ⟨⟨comp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) val.scale_pos.le),
    (dn P y _ val).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)⟩,
    fun f => bound _ f (G.second y f),fun u f => bound _ _ (G.residual y u f),?_⟩
  intro A f hf
  apply OnBall.mono (bound _ f (G.second y f)) (Set.Subset.refl _)
  rw [mul_assoc B M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (src P ha1 hf) hB.le)
    (Real.rpow_nonneg hs.le _)

end Ricci5.Kummer.RealGeometry
