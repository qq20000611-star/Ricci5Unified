import Ricci5.KummerAtlasInverse
import Ricci5.KummerEndpointInverse
import Ricci5.KummerTestSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Right-hand sides measured only on the selected solution atlas.
All radii and both constants precede the choice of cut background.
The same atlas works for every right-hand side. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open Annular Ricci5.LocalMetric.ShiftedSlice

open Schauder.SecondOrder

theorem cut_atlas_inverse {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P ε →
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∀ {f : OneForm} {F : ℝ}, 0 ≤ F → PatchBound P p ν α (δ/2) F f →
        ∃ u : OneForm, BallSolution P p ν α δ (C*F) (D*F) u f ∧
          ∀ v, ChartSolution P p ν δ v f ↔ v = u := by
  obtain ⟨r,δ,C,D,hr,hd,le,hc,hD,solve⟩ := cut_uniform_test_inverse lo hi ha hb
  obtain ⟨s,K,hs,hK,bound⟩ :=
    cut_atlas_comparison lo ha hb hd (half_pos hd) (half_lt_self hd).le
  refine ⟨min r s,δ,C*K,D*K,lt_min hr hs,hd,le,mul_pos hc hK,mul_pos hD hK,?_⟩
  intro P small
  have sa : SmallScale P r := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have sb : SmallScale P s := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  obtain ⟨p,H⟩ := solve P sa
  obtain ⟨u,_,unique⟩ := H (TestSource.bound (0 : TestSource P ν α))
  have valid := ((unique u).mpr rfl).valid
  refine ⟨p,valid,?_⟩
  intro f F hF hf
  rw [mul_assoc C,mul_assoc D]
  exact H (bound sb valid hF hf)

end Ricci5.Kummer.RealGeometry
