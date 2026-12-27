import Ricci5.KummerAtlasCenter
import Ricci5.KummerCapCenterInverse
import Ricci5.KummerConeCenterInverse
import Ricci5.KummerConeUnitWindow
import Ricci5.KummerScaleInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The inverse at every selected center is bounded on the actual
truncated Kummer background. Only validity of the atlas is required. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open Annular Ricci5.LocalMetric.ShiftedSlice

theorem atlas_center_inverse {δ : ℝ} (hd : 0 < δ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
      SmallScale P ε → A.valid P y δ → ∀ i j : I, |(A.metric P A.center)⁻¹ i j| ≤ K := by
  obtain ⟨a,C,ha,hc,cap⟩ := cap_center_inverse hd
  obtain ⟨r,hr,window⟩ := cone_unit_window
  obtain ⟨D,_,cone⟩ := cone_center_inverse
  refine ⟨min a r,max C (max D 1),lt_min ha hr,hc.trans_le (le_max_left _ _),?_⟩
  intro P A y small valid i j
  cases A with
  | flat x =>
    exact (flat_center_inverse P x i j).trans ((le_max_right _ _).trans (le_max_right _ _))
  | cap b k z =>
    have near : SmallScale P a := ⟨(lt_min_iff.mp small.1).1,
      (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
    exact (cap (z:=z) near valid.2.1 b k i j).trans (le_max_left _ _)
  | cone b k s z =>
    have near : SmallScale P r := ⟨(lt_min_iff.mp small.1).2,
      (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
    have unit : flatNorm z = 1 := valid.1.1.2.1
    obtain ⟨hQ,hD⟩ := window near (r:=s) valid.1.2.1
    rw [SchauderPatch.center,cone_center_matrix P b k valid.1.1.1 unit]
    exact (cone hQ hD unit i j).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem cut_atlas_comparison {ν α δ s : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (hs : 0 < s) (le : s ≤ δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P ε → (∀ y, (p y).valid P y δ) → PatchComparison P p ν α s C := by
  obtain ⟨r,K,hr,hk,inv⟩ := atlas_center_inverse hd
  obtain ⟨C,hc,cmp⟩ := cut_patch_comparison lo ha hb hd hs le hk.le
  refine ⟨min r 1,C,lt_min hr one_pos,hc,?_⟩
  intro P p small valid
  have near : SmallScale P r := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  intro B f hB b
  exact cmp (lt_min_iff.mp small.1).2.le valid (fun y => inv near (valid y)) hB b

end Ricci5.Kummer.RealGeometry
