import Ricci5.KummerOrbitRelativeProducts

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
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instRelativeSymbolTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


abbrev TripleInput := Labels × C2 → ChartTriple

def symRow (j : Fin 3) : ChartTriple →L[ℝ] ChartTriple →L[ℝ] Period :=
  (2:ℝ)⁻¹ • (crossRow j + (crossRow j).flip)

theorem symbol_row_value (U X Y : ChartTriple) (j : Fin 3) :
    coupledSymbol U X Y j = crossRow j Y U + symRow j Y X := by
  rw [coupledSymbol_apply]
  simp only [balanceVariation,symRow,_root_.smul_apply,_root_.add_apply,
    ContinuousLinearMap.flip_apply,map_zero,_root_.zero_apply,zero_add,add_zero]

theorem symbol_row_rate {W X : TripleInput} {z : Labels × C2}
    (sw : ContDiffAt ℝ ∞ W z) (sx : ContDiffAt ℝ ∞ X z)
    (Y : ChartTriple) (j : Fin 3) (p : Labels) :
    paramDiff p (fun w => coupledSymbol (W w) (X w)) z Y j =
      crossRow j Y (paramDiff p W z) + symRow j Y (paramDiff p X z) := by
  let f := fun w => coupledSymbol (W w) (X w)
  have df : DifferentiableAt ℝ f z :=
    (coupledSymbol_smooth.contDiffAt.comp z (sw.prodMk sx)).differentiableAt (by simp)
  let L := (ContinuousLinearMap.proj j : (Fin 3 → Period) →L[ℝ] Period).comp
    (ContinuousLinearMap.apply ℝ (Fin 3 → Period) Y)
  have eq : L ∘ f = (crossRow j Y) ∘ W + (symRow j Y) ∘ X := by
    funext w
    exact symbol_row_value _ _ _ _
  have dy := df.hasFDerivAt.clm_apply (hasFDerivAt_const Y z)
  have a := (ContinuousLinearMap.proj j : (Fin 3 → Period) →L[ℝ] Period).hasFDerivAt.comp z dy
  have e : (fun w => f w Y j) = (crossRow j Y) ∘ W + (symRow j Y) ∘ X := eq
  have b := ((crossRow j Y).hasFDerivAt.comp z (sw.differentiableAt (by simp)).hasFDerivAt).add
    ((symRow j Y).hasFDerivAt.comp z (sx.differentiableAt (by simp)).hasFDerivAt)
  have c := b.congr_of_eventuallyEq (Eventually.of_forall (congrFun e))
  have t := DFunLike.congr_fun (a.unique c) (p,(0:C2))
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,_root_.add_apply,
    ContinuousLinearMap.flip_apply,_root_.zero_apply,map_zero,zero_add] at t
  exact t

def gramBackground (j : Fin 3) (W : TripleInput) (z : Labels × C2) :=
  balanceRow j (W z) 0

theorem gramBackground_smooth (j : Fin 3) {W : TripleInput} {z : Labels × C2}
    (h : ContDiffAt ℝ ∞ W z) : ContDiffAt ℝ ∞ (gramBackground j W) z := by
  have a := (variationCross_smooth.contDiffAt.comp z (h.prodMk h))
  have b := contDiffAt_pi.mp a j
  unfold gramBackground
  simp only [balanceRow,map_zero,_root_.zero_apply,zero_add,add_zero]
  exact b.const_smul _

theorem gramBackground_rate (j : Fin 3) {W : TripleInput} {z : Labels × C2}
    (h : ContDiffAt ℝ ∞ W z) (p : Labels) :
    paramDiff p (gramBackground j W) z =
      (2:ℝ)⁻¹ • (crossRow j (paramDiff p W z) (W z) + crossRow j (W z) (paramDiff p W z)) := by
  unfold paramDiff gramBackground
  rw [balanceRow_fderiv (g:=fun _ => (0:ChartTriple)) (h.differentiableAt (by simp))
    (differentiableAt_const _)]
  simp [balanceVariation]

def lowerSource (j : Fin 3) (W X : TripleInput) (l : List Labels) (z : Labels × C2) :=
  -(pairSum (crossRow j) X W (lowerPairs true l) z +
    pairSum (symRow j) X X (lowerPairs false l) z + relativeJet l (gramBackground j W) z)

theorem lowerSource_step {W X : TripleInput} {z : Labels × C2}
    (sw : ContDiffAt ℝ ∞ W z) (sx : ContDiffAt ℝ ∞ X z)
    (j : Fin 3) (p q : Labels) (l : List Labels) :
    lowerSource j W X (p::q::l) z =
      paramDiff p (lowerSource j W X (q::l)) z -
      paramDiff p (fun w => coupledSymbol (W w) (X w)) z (relativeJet (q::l) X z) j := by
  obtain ⟨sa,da⟩ := pairSum_derivative (crossRow j) sx sw p (lowerPairs true (q::l))
  obtain ⟨sb,db⟩ := pairSum_derivative (symRow j) sx sx p (lowerPairs false (q::l))
  have sg := relativeJet_smooth (q::l) (gramBackground_smooth j sw)
  have d := (((sa.differentiableAt (by simp)).hasFDerivAt.add
    (sb.differentiableAt (by simp)).hasFDerivAt).add
    (sg.differentiableAt (by simp)).hasFDerivAt).neg
  have e : paramDiff p (lowerSource j W X (q::l)) z =
      -(pairSum (crossRow j) X W (derivePairs p (lowerPairs true (q::l))) z +
        pairSum (symRow j) X X (derivePairs p (lowerPairs false (q::l))) z +
        relativeJet (p::q::l) (gramBackground j W) z) := by
    rw [←da,←db]
    exact DFunLike.congr_fun d.fderiv (p,0)
  rw [e,symbol_row_rate sw sx,lowerSource,lowerPairs,lowerPairs]
  simp only [pairSum,relativeJet,paramDiff]
  abel


theorem VariationData.relative_split {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : CorrectionMap} {P : BackgroundScale} {d : ℝ}
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (joint : JointSmoothFamily M A T d) (b : ModeSite)
    (hb : CommonSite M (closedBall 0 d) b) (j : Fin 3)
    (l : List Labels) (ne : l ≠ []) (z : Labels × C2) (hz : z ∈ spatialDomain (d/2)) :
    chartView (relativeSource M A T l) b z j =
      lowerSource j (b.background M A) (chartView (solutionField T) b) l z := by
  let W := b.background M A
  let X := chartView (solutionField T) b
  induction l generalizing z with
  | nil => contradiction
  | cons p l ih =>
    have sw : ContDiffAt ℝ ∞ W z := data.background_reg hd b z hz
    have sx : ContDiffAt ℝ ∞ X z := (joint b hb).1.contDiffAt ((spatialDomain_open _).mem_nhds hz)
    cases l with
    | nil =>
      rw [relativeSource,lowerSource]
      simp only [lowerPairs,ite_true,Bool.false_eq_true,ite_false,pairSum,
        relativeJet,add_zero,gramBackground_rate j (data.background_reg hd b z hz)]
      rfl
    | cons q l =>
      let R := chartView (relativeSource M A T (q::l)) b
      have e : (fun w => R w j) =ᶠ[𝓝 z] lowerSource j W X (q::l) := by
        filter_upwards [(spatialDomain_open _).mem_nhds hz] with w hw
        exact ih (by simp) w hw
      have dr : DifferentiableAt ℝ R z :=
        ((data.relative_source_regular hd joint (q::l) b hb 0).base.diff z hz)
      have proj := (ContinuousLinearMap.proj j : (Fin 3 → Period) →L[ℝ] Period).hasFDerivAt.comp
        z dr.hasFDerivAt
      have a : paramDiff p (lowerSource j W X (q::l)) z = paramDiff p R z j :=
        DFunLike.congr_fun (proj.congr_of_eventuallyEq e.symm).fderiv (p,0)
      rw [relativeSource,lowerSource_step sw sx,a]
      rfl

end Ricci5.Kummer.Forms.IndependentMarking
