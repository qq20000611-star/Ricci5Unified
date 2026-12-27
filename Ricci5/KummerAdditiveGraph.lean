import Ricci5.KummerGaugeResponse
import Ricci5.KummerWeightedJetReading
import Ricci5.KummerAdditiveForcing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both sides of the actual Bianchi equation are linear in the
unknown and the prescribed velocity respectively. The linearity of the
second jet is used only at interior points. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
set_option synthInstance.maxSize 8192
local instance graph1 : NormedAddCommGroup FullJet := inferInstance
local instance graph2 : NormedSpace ℝ FullJet := inferInstance

set_option maxHeartbeats 3200000 in
theorem additive_graph {m ν α δ : ℝ} (hm : 0 < m) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ u ∈ ball (0:Tip → ℝ) ρ,
      GaugeGraph (fun h (w : WeightedC2 P p ν α δ) => AdditiveGaugeEquation m u h w) := by
  obtain ⟨r,ρ,_,_,_,hr,hρ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨t,τ,_,_,ht,hτ,_,_,inputs⟩ := additive_inputs hm one_pos
  refine ⟨min (min r t) capScaleThreshold,min ρ τ,
    lt_min (lt_min hr ht) capScaleThreshold_pos,lt_min hρ hτ,?_⟩
  intro P p sm valid u hu
  have red {a : ℝ} (l : min (min r t) capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨sm.1.trans_le l,sm.2.1.trans_le l,sm.2.2.trans_le l⟩
  have cap := red (min_le_right _ _)
  obtain ⟨ds,dc,_⟩ := jet P (red ((min_le_left _ _).trans (min_le_left _ _))) u
    (ball_subset_ball (min_le_left ρ τ) hu)
  have hits := (inputs P (red ((min_le_left _ _).trans (min_le_right _ _))) u
    (ball_subset_ball (min_le_right ρ τ) hu)).2.2.1
  let J := Σ y : Resolved, (ball (p y).center δ) × I
  let W := WeightedC2 P p ν α δ
  have rows (j : J) : ∃ (A : W →L[ℝ] ℝ) (B : (Tip → ℝ) →L[ℝ] ℝ),
      ∀ (h : Tip → ℝ) (w : W),
        (roughOne (additiveCharts m P p u j.1) (weightedRead j.1 w) j.2.1.val j.2.2 = A w) ∧
        (TipBianchiRow P p ν (additiveFactor m P) (additiveScales m P)
          u h j.1 j.2.1.val j.2.2 = B h) := by
    rcases j with ⟨y,⟨x,hx⟩,i⟩
    obtain ⟨L,read⟩ := (weighted_jet_reading (P:=P) (ν:=ν) (α:=α) hd y).linear x hx
    let s := additiveScales m P
    let b := bianchiRows P p ν (s u (tipAt y)) y x i
    let V := (ContinuousLinearMap.proj (tipAt y) : (Tip → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ s u)
    refine ⟨(roughCLM (additiveCharts m P p u y) 1 i x).comp L,V.smulRight b,?_⟩
    intro h w
    have reg : LocalMetric.RegularAt (additiveCharts m P p u y) x :=
      regular_smul (areaPath_regular_at cap valid le (hits (tipAt y)) y x hx)
        (additiveFactor_pos hm P u)
    constructor
    · rw [ContinuousLinearMap.comp_apply,← read,weightedRead,roughCLM_apply reg (w.patch_regular y hx),one_mul]
    · exact congrFun (tip_bianchi_rate (ν:=ν) cap valid le hits (additiveFactor_pos hm P u)
        (dc.1.differentiableAt (by simp)) (ds.1.differentiableAt (by simp)) h y x hx) i
  choose A B spec using rows
  refine ⟨J,A,B,?_⟩
  intro h w
  constructor
  · intro eq j
    rw [← (spec j h w).1,← (spec j h w).2]
    exact congrFun (eq j.1 _ j.2.1.property) j.2.2
  · intro eq y x hx
    funext i
    let j : J := ⟨y,⟨x,hx⟩,i⟩
    exact (spec j h w).1.trans ((eq j).trans (spec j h w).2.symm)

end Ricci5.Kummer.RealGeometry
