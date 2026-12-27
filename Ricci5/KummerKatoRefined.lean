import Ricci5.KummerKatoProjection

/-! # Refined Kato inequality in the geometric frame with its sharp factor 3/2 -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

def speedSq (a : ℝ) (H : FrameJet.Field) (x : Space4) :=
  ∑ i, contract (frameNabla a H i x) (frameNabla a H i x)
def sizeSq (H : FrameJet.Field) (x : Space4) := contract (H x) (H x)
def variation (a : ℝ) (H : FrameJet.Field) (x : Space4) (i : Fin 4) :=
  contract (H x) (frameNabla a H i x)

theorem speed_nonneg (a : ℝ) (H : FrameJet.Field) (x : Space4) : 0 ≤ speedSq a H x :=
  Finset.sum_nonneg fun _ _ => contract_nonneg _

theorem size_nonneg (H : FrameJet.Field) (x : Space4) : 0 ≤ sizeSq H x := contract_nonneg _

theorem refined (p : ∀ᶠ y in 𝓝 x, LeftForm (H y)) (b : delta a H x = 0) :
    3 * ∑ i, variation a H x i ^ 2 ≤ 2 * sizeSq H x * speedSq a H x := by
  obtain ⟨u,h⟩ := p.self_of_nhds
  choose B e using fun i => (show ∃ v, frameNabla a H i x = quaternionMatrix v
    from LeftForm.nabla a p i)
  have d : symbol B = 0 := by
    unfold delta at b
    simp_rw [e] at b
    exact b
  have l : speedSq a H x = 4 * dot B B := by
    simp only [speedSq,e,entry_pair,dot,dotProduct,Finset.mul_sum]
  rw [l]
  simp only [sizeSq,variation,h,e,entry_pair,mul_pow,← Finset.mul_sum]
  linarith only [constrained B d u]

end Ricci5.Kato
