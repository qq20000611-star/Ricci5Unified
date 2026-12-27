import Ricci5.KummerBianchiPair
import Ricci5.KummerAreaDescent

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Assembly of the genuine covector B_g(∂_b g). The map read at a
center is fixed before differentiation. Its weight is ν+2, hence the
rescaled Bianchi row carries the factor scale^(ν+1). -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

def bianchiRows (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν b : ℝ) :
    PatchRows := fun y x => (p y).scale P ^ (ν+1) • radialGauge P (p y) b x

variable {P : BackgroundScale} {δ b : ℝ} {p : Resolved → SchauderPatch}

set_option maxHeartbeats 1600000 in
theorem bianchi_assembled (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (hb : b ∈ ball (1:ℝ) (1/2))
    (reg : ∀ c ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ,
      LocalMetric.RegularAt (areaPath P p c y) x) (ν : ℝ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    (p y).read P (ν+2) (assemble valid hd (ν+2) (bianchiRows P p ν b)) x =
      bianchiRows P p ν b y x := by
  obtain ⟨s⟩ := area_site (capScaleChange_S P b) (valid y) hx (reg b hb y x hx).positive
  obtain ⟨a,ha,_⟩ := s.data.self_of_nhds
  let z := s.index.param a
  have hz : (p z).center ∈ ball (p z).center δ := mem_ball_self hd
  obtain ⟨t⟩ := area_site (capScaleChange_S P b) (valid z) hz (reg b hb z _ hz).positive
  obtain ⟨q,hq,_⟩ := t.data.self_of_nhds
  have meet : t.index.param q = z := center_site_eq (valid z) hd (site_read_point t q hq)
  obtain ⟨F,hit,smooth,pair⟩ := site_pair_transition s t a q ha hq meet
  have inside : F x ∈ ball (p z).center δ := by rw [hit]; exact hz
  have law := bianchi_pair sm (valid y) (valid z) le hb hx inside
    (fun c hc => reg c hc y) (fun c hc => reg c hc z) smooth pair
  have read (f : OneForm) : (p y).read P 1 f =ᶠ[𝓝 x] pullForm F ((p z).read P 1 f) := by
    filter_upwards [smooth.eventually (by norm_num),pair] with w df h
    exact form_of_pair (df.differentiableAt (by norm_num)) (h f)
  have ry := (valid y).scale_pos
  have rz := (valid z).scale_pos
  have e := weighted_read_transition ry rz read (ν+2)
    (assemble valid hd (ν+2) (bianchiRows P p ν b))
  rw [e.eq_of_nhds,Pi.smul_apply,pullForm,hit,assemble_center]
  simp only [bianchiRows,law,pullForm,hit,Matrix.mulVec_smul,smul_smul]
  rw [show ν+2-1=ν+1 by ring,Real.div_rpow ry.le rz.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos rz _).ne']

end Ricci5.Kummer.RealGeometry
