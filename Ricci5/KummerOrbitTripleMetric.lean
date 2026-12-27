import Ricci5.KummerOrbitTripleRatio

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
open private pf_transform from Ricci5.KummerGlobalMongeDensity

def wedgeBilinear (B : ChartTriple) : C2 →ₗ[ℝ] C2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (wedgeMetric B)
    (by intros; simp [wedgeMetric,add_div])
    (by intros; simp [wedgeMetric,mul_div_assoc])
    (by intros; simp [wedgeMetric,add_div])
    (by intros; simp [wedgeMetric,mul_div_assoc])

def wedgeSign (B : ChartTriple) : ℝ := if 0 < wedgeMetric B (1,0) (1,0) then 1 else -1

def tripleMetric (B : ChartTriple) := wedgeSign B • wedgeBilinear B

theorem tripleMetric_apply (B : ChartTriple) (x y : C2) :
    tripleMetric B x y = wedgeSign B * wedgeMetric B x y := rfl

theorem wedgeMetric_pull {B C : ChartTriple} {D : C2 →L[ℝ] C2}
    (ha : ∀ i v w, B i ![v,w] = C i ![D v,D w]) (p : formPf (B 0) ≠ 0) (x y : C2) :
    wedgeMetric B x y = wedgeMetric C (D x) (D y) := by
  have slot i v : twoSlot (B i) v = (twoSlot (C i) (D v)).comp D :=
    ContinuousLinearMap.ext (ha i v)
  have e := pf_transform (ha 0)
  have ne : D.toLinearMap.det ≠ 0 := left_ne_zero_of_mul (e ▸ p)
  rw [wedgeMetric,wedgeMetric,slot,slot,bracket_pull (ha 0),e,mul_div_mul_left _ _ ne]

variable {B : ChartTriple}

theorem UnitWedge.sign (h : UnitWedge B) {x : C2} (hx : x ≠ 0) :
    wedgeSign B = if 0 < wedgeMetric B x x then 1 else -1 := by
  have dim : 1 < Module.finrank ℝ C2 := by rw [components.finrank_eq]; simp
  have pc := (isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank dim) 0).isConnected.isPreconnected
  have cont : Continuous (fun v => wedgeMetric B v v) := by
    let L := (wedgeBilinear B).toContinuousBilinearMap
    exact (L.continuous.clm_apply continuous_id)
  have step (v w : C2) (hv : v ≠ 0) (hw : w ≠ 0)
      (hp : 0 < wedgeMetric B v v) : 0 < wedgeMetric B w w := by
    by_contra! hn
    obtain ⟨z,hz,he⟩ := pc.intermediate_value (a:=w) (b:=v) hw hv
      cont.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hp.le⟩)
    exact h.nonzero hz he
  have ne : ((1,0) : C2) ≠ 0 := by simp
  exact if_congr ⟨step _ _ ne hx,step _ _ hx ne⟩ rfl rfl

theorem UnitWedge.positive (h : UnitWedge B) {x : C2} (hx : x ≠ 0) :
    0 < tripleMetric B x x := by
  rw [tripleMetric_apply,h.sign hx]
  split
  · simpa using (show 0 < wedgeMetric B x x by assumption)
  · simp only [neg_one_mul,neg_pos]; exact lt_of_le_of_ne (le_of_not_gt (by assumption)) (h.nonzero hx)

theorem UnitWedge.sign_pull (h : UnitWedge B) {C : ChartTriple} (k : UnitWedge C)
    {D : C2 →L[ℝ] C2} (ha : ∀ i v w, B i ![v,w] = C i ![D v,D w]) :
    wedgeSign B = wedgeSign C := by
  have ne : ((1,0) : C2) ≠ 0 := by simp
  have nx := h.nonzero ne
  rw [wedgeMetric_pull ha h.pos.ne'] at nx
  have nd : D (1,0) ≠ 0 := by
    intro e
    apply nx
    rw [e]; simp [wedgeMetric]
  rw [h.sign ne,k.sign nd,wedgeMetric_pull ha h.pos.ne']

theorem UnitWedge.pull (h : UnitWedge B) {C : ChartTriple} (k : UnitWedge C)
    {D : C2 →L[ℝ] C2} (ha : ∀ i v w, B i ![v,w] = C i ![D v,D w]) (x y : C2) :
    tripleMetric B x y = tripleMetric C (D x) (D y) := by
  rw [tripleMetric_apply,tripleMetric_apply,h.sign_pull k ha,wedgeMetric_pull ha h.pos.ne']

namespace UnitWedge
variable (h : UnitWedge B)
abbrev first := slotRatio (B 0) (B 1) h.pos.ne'
abbrev second := slotRatio (B 0) (B 2) h.pos.ne'

theorem first_sq (x : C2) : h.first (h.first x) = -x :=
  slotRatio_sq _ _ _ (h.equal 1) (h.orth 0 1 (by decide)) x

theorem second_sq (x : C2) : h.second (h.second x) = -x :=
  slotRatio_sq _ _ _ (h.equal 2) (h.orth 0 2 (by decide)) x

theorem anti (x : C2) : h.first (h.second x) = -h.second (h.first x) :=
  slotRatio_anti _ _ _ _ (h.orth 0 1 (by decide)) (h.orth 0 2 (by decide))
    (h.orth 1 2 (by decide)) x

include h in
theorem raw (x y : C2) : wedgeMetric B x y = twoSlot (B 0) (h.first x) (h.second y) := by
  rw [wedgeMetric,←slotRatio_slot (B 0) (B 2) h.pos.ne',wedge_slot,
    mul_div_cancel_left₀ _ h.pos.ne',first,slotRatio_slot]

include h in
theorem symmetric (x y : C2) : tripleMetric B x y = tripleMetric B y x := by
  rw [tripleMetric_apply,tripleMetric_apply,h.raw,h.raw,slot_skew (B 0) (h.first y),
    ←slotRatio_adj (B 0) (B 2),←slotRatio_adj (B 0) (B 1) _ (h.second x),h.anti,
    map_neg,_root_.neg_apply,neg_neg]

def quat : Fin 3 → Module.End ℝ C2 :=
  ![h.first.comp h.second,h.second,-h.first]

theorem quat_sq (i : Fin 3) (x : C2) : h.quat i (h.quat i x) = -x := by
  fin_cases i
  · change h.first (h.second (h.first (h.second x))) = -x
    rw [h.anti,h.first_sq,map_neg,neg_neg,h.second_sq]
  · exact h.second_sq x
  · change -h.first (-h.first x) = -x
    rw [map_neg,neg_neg,h.first_sq]

theorem quat_mul (x : C2) :
    h.quat 0 (h.quat 1 x) = h.quat 2 x ∧ h.quat 1 (h.quat 0 x) = -h.quat 2 x := by
  change h.first (h.second (h.second x)) = -h.first x ∧
    h.second (h.first (h.second x)) = - -h.first x
  rw [h.second_sq,map_neg,h.anti,map_neg,h.second_sq]
  simp

theorem fundamental (i : Fin 3) (x y : C2) :
    tripleMetric B (h.quat i x) y = wedgeSign B * B i ![x,y] := by
  rw [tripleMetric_apply,h.raw]
  congr 1
  change twoSlot (B 0) (h.first (h.quat i x)) (h.second y) = twoSlot (B i) x y
  rw [←slotRatio_adj (B 0) (B 2)]
  fin_cases i
  · change twoSlot (B 0) (h.second (h.first (h.first (h.second x)))) y = twoSlot (B 0) x y
    rw [h.first_sq,map_neg,h.second_sq,neg_neg]
  · change twoSlot (B 0) (h.second (h.first (h.second x))) y = twoSlot (B 1) x y
    rw [h.anti,map_neg,h.second_sq,neg_neg,first,slotRatio_slot]
  · change twoSlot (B 0) (h.second (h.first (-h.first x))) y = twoSlot (B 2) x y
    rw [map_neg,h.first_sq,neg_neg,second,slotRatio_slot]

theorem isometry (i : Fin 3) (x y : C2) :
    tripleMetric B (h.quat i x) (h.quat i y) = tripleMetric B x y := by
  have skew : tripleMetric B (h.quat i x) (h.quat i y) =
      -tripleMetric B (h.quat i (h.quat i y)) x := by
    rw [h.fundamental,h.fundamental]
    change wedgeSign B * twoSlot (B i) x (h.quat i y) =
      -(wedgeSign B * twoSlot (B i) (h.quat i y) x)
    rw [slot_skew,mul_neg]
  rw [skew,h.quat_sq,map_neg,LinearMap.neg_apply,neg_neg,h.symmetric]

end UnitWedge
end Ricci5.Kummer.Forms.IndependentMarking
