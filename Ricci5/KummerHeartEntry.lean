import Ricci5.KummerHeartView

/-! # Properties of the fixed charts on shrinking cylinders -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

theorem entry (w : Batch (L:=L) e p n) (f : ∀ i, Focus (w.index i)) (q : C2) :
    ∀ᶠ i in p, dilate (scale f i) q ∈ affineDomain ∧
      radiusSq (dilate (scale f i) q) ≤ Outside.width L (w.index i).l ^ 2 := by
  have d := ((small w f).pow 2).mul_const (radiusSq q)
  have r := (small w f).mul_const (radiusSq q)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at d
  rw [zero_mul] at r
  filter_upwards [d.eventually (gt_mem_nhds (sq_pos_of_pos coreRadius_pos)),
    r.eventually (ge_mem_nhds (show (0:ℝ)<16 by norm_num))] with i h b
  have a := (f i).positive
  have k : 16*scale f i ≤ Outside.width L (w.index i).l ^ 2 :=
    Outside.wide (w.index i).small (w.index i).cut (w.index i).phase (f i).t (Circle.exp (f i).u)
  change radiusSq _ < coreRadius^2 ∧ _
  rw [CapScale.dilate_radius]
  exact ⟨h,by rw [pow_two,mul_assoc]; exact
    (mul_le_mul_of_nonneg_left b a.le).trans ((mul_comm _ _).le.trans k)⟩

theorem clear (h : 0 < r) (u : ℝ) (l : dilate r (lateral x) ∈ affineDomain) :
    lateral (CapLens.frame r (CapLens.center r 0 u + r • x)) ∈ affineDomain := by
  rw [position h,CapLens.frame_at h]
  simpa only [lateral,flat.symm_apply_apply] using l

end Ricci5.Heart
