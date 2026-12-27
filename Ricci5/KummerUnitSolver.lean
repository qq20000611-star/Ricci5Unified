import Ricci5.KummerUnitLimit
import Ricci5.KummerSchauderInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Use one system of patches for the smooth inverse and all bounded
pointwise limits. Every normalized smooth solution belongs to the limit
class via the constant sequence with scale one. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer
open FibreWeight Concentration Concentration.Physical

namespace Concentration.Physical.CutMetric

theorem UnitLimit.of_normalized {P : BackgroundScale} {ν β : ℝ} {u f : OneForm}
    (h : Normalized P ν β u f) : UnitLimit P ν β u f := by
  refine ⟨h.1.charts,1,fun _ => u,fun _ => f,one_pos,fun _ => h.1.equation,fun _ => h.2,
    fun _ => ?_,fun _ _ => tendsto_const_nhds,fun _ _ => tendsto_const_nhds⟩
  simpa only [inv_one,one_smul] using h

end Concentration.Physical.CutMetric

namespace RealGeometry
open Concentration.Physical.CutMetric

/-- The patch for each point is fixed before choosing either smooth data
for the inverse or a pointwise limit to test on that patch. -/
theorem cut_unit_inverse {ν β : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < β) (hb : β < 1)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ P : BackgroundScale, SmallScale P δ →
      ∀ y : Resolved, ∃ A : SchauderPatch, A.valid P y δ ∧
        ∀ u f, UnitLimit P ν β u f → A.estimate P ν β δ δ⁻¹ u) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P ε →
        ∃ G : SchauderInverse P lo ha hb δ C D,
          ∀ y u f, UnitLimit P ν β u f → (G.patch y).estimate P ν β δ δ⁻¹ u := by
  obtain ⟨ε,C,he,hc,H⟩ := cut_inverse lo hi ha hb
  obtain ⟨δ,hd,h1,cover⟩ := h
  refine ⟨min ε δ,δ,C,max 1 C * δ⁻¹,lt_min he hd,hd,h1,hc,by positivity,?_⟩
  intro P small
  obtain ⟨G⟩ := H P ⟨(lt_min_iff.mp small.1).1,(lt_min_iff.mp small.2.1).1,
    (lt_min_iff.mp small.2.2).1⟩
  choose patch valid bound using cover P ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  have smooth (y : Resolved) : (patch y).unitEstimate P ν β δ :=
    fun u f huf => bound y u f (UnitLimit.of_normalized huf)
  exact ⟨⟨G,patch,valid,fun y => G.second_of_unit hc (smooth y)⟩,bound⟩

end RealGeometry
end Ricci5.Kummer
