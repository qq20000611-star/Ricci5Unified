import Ricci5.KummerBianchiDescent
import Ricci5.KummerAreaSource
import Ricci5.KummerAtlasInverse
import Ricci5.KummerRelativeBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A global source in the reference test space, obtained from the
actual Bianchi covector for the deformed metric. The Bianchi equation
is checked on each open ball, not only at its center. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

theorem area_forcing {ν α δ : ℝ} (lo : 0 < ν) (hi : ν < 2) (hd : 0 < δ)
    (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ b ∈ ball (1:ℝ) (1/2),
      ∃ f : TestSource P ν α, ‖f‖ ≤ C * P.a^(ν+1) ∧
        ∀ y, ∀ x ∈ ball (p y).center δ,
          (p y).read P (ν+2) (TestSource.toForm f) x = bianchiRows P p ν b y x := by
  obtain ⟨r,hr,h⟩ := area_bianchi_source lo hi hd le ha hb
  obtain ⟨D,hD,loc⟩ := h []
  obtain ⟨s,K,hs,hK,comp⟩ := cut_atlas_comparison lo ha hb hd (half_pos hd) (half_lt_self hd).le
  obtain ⟨t,M,_,ht,_,_,bounds⟩ := area_metric_bounds ha hb hd le
  refine ⟨min (min r s) (min t capScaleThreshold),K*D,lt_min (lt_min hr hs)
    (lt_min ht capScaleThreshold_pos),mul_pos hK hD,?_⟩
  intro P p small valid b hit
  have red {a : ℝ} (h : min (min r s) (min t capScaleThreshold) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have near := (bounds (red ((min_le_right _ _).trans (min_le_left _ _))) valid).1
  have read := bianchi_assembled (red ((min_le_right _ _).trans (min_le_right _ _))) valid
    hd le hit (fun c hc => (near c (ball_subset_closedBall hc) (dist c 1) le_rfl).regular) ν
  let F := assemble valid hd (ν+2) (bianchiRows P p ν b)
  have patch : PatchBound P p ν α (δ/2) (D*P.a^(ν+1)) F := by
    intro y j
    apply (loc (red ((min_le_left _ _).trans (min_le_left _ _))) (valid y) b hit j).of_eqOn
    intro x hx
    exact congrFun (read y x (closedBall_subset_ball (half_lt_self hd) hx)).symm j
  have test := comp (red ((min_le_left _ _).trans (min_le_right _ _))) valid
    (mul_nonneg hD.le (Real.rpow_nonneg P.ha.le _)) patch
  rw [mul_assoc K]
  exact ⟨TestSource.ofBound test,TestSource.ofBound_norm_le test,read⟩

end Ricci5.Kummer.RealGeometry
