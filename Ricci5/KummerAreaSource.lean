import Ricci5.KummerAreaBianchi
import Ricci5.KummerAreaSourceScale
import Ricci5.KummerAreaHolder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scale in the Bianchi source is ν+1: the covector has weight
ν+2 and the coordinate pullback already includes one length factor. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open GaugeWeight

theorem area_bianchi_source {α ν δ : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : List (Option I), ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P r → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ j,
        Box (closedBall A.center (δ/2)) (δ/2) α
          (fun x => A.scale P ^ (ν+1) * mixD l (areaBianchi P A j) (b,x))
          (D * P.a^(ν+1)) := by
  obtain ⟨r,hr,get⟩ := area_bianchi_decay hd le
  obtain ⟨K,hk,scale⟩ := area_source_scale hd lo hi
  refine ⟨r,hr,?_⟩
  intro l
  obtain ⟨C,hc,h⟩ := get l
  refine ⟨C*K,mul_pos hc hk,?_⟩
  intro P A y small valid b hit j
  have box := h.holder hc hd le ha hb small valid hit j
  have pos := Real.rpow_pos_of_pos valid.scale_pos (ν+1)
  have size : A.scale P ^ (ν+1) * (C * (P.a / radiusAt P.a y)^4) ≤ C*K * P.a^(ν+1) := by
    rw [mul_left_comm,mul_assoc C K]
    exact mul_le_mul_of_nonneg_left (scale valid) hc.le
  apply Box.mono _ size
  refine ⟨mul_nonneg pos.le box.nonneg,?_,?_⟩
  · intro x hx
    rw [abs_mul,abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left (box.sup x hx) pos.le
  · intro x hx z hz
    rw [← mul_sub,abs_mul,abs_of_pos pos,mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (box.osc x hx z hz) pos.le

end Ricci5.Kummer.RealGeometry
