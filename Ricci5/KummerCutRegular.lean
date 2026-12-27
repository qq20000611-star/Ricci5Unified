import Ricci5.KummerBackgroundEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local regularity of all three background matrices, including every
point of the transition annulus for fixed positive scale parameters. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

open Annular

theorem regular_cap (P : BackgroundScale) (q : affineDomain) :
    RegularAt (CapBlowup.background P) (coord q.val) := by
  constructor
  · have o := (affineDomain_open.preimage coord.symm.continuous)
    have m : coord q.val∈coord.symm ⁻¹' affineDomain := by simpa using! q.property
    filter_upwards [o.mem_nhds m] with x hx
    have p := (cap_represents P 0 false ⟨coord.symm x,hx⟩).positive
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using! p
  · intro j k
    let u := coord.symm (ax j)
    let v := coord.symm (ax k)
    have w : ContDiff ℝ (⊤ : ℕ∞) (fun y => realPair (metricFrame P.a P.S y) u v) :=
      Complex.reCLM.contDiff.comp ((chart_pair_smooth P.ha P.hS (.cap 0 false)).comp
        (f:=fun y => (y,u,v)) (contDiff_id.prodMk contDiff_const))
    exact ((w.comp coord.symm.contDiff).contDiffAt).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))

theorem regular_flat (x : E) : RegularAt (FlatCone.flatMetric 1) x := by
  refine ⟨Eventually.of_forall fun _ => ?_,fun _ _ => contDiffAt_const⟩
  simpa only [FlatCone.flatMetric,one_smul] using! (Matrix.PosDef.one : (1 : Mat).PosDef)

theorem regular_annulus (P : BackgroundScale) {x : E} (hx : x≠0)
    (hr : Hopf.mass x<coreRadius^2) : RegularAt (annulus P) x := by
  constructor
  · filter_upwards [isOpen_ne.mem_nhds hx,
      (isOpen_lt FlatCone.mass_smooth.continuous continuous_const).mem_nhds hr] with y hy hd
    obtain ⟨i,q,hl,he⟩ := lift_site hy hd
    have p := (cone_represents P 0 i q _ hl he).positive
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using! p
  · intro j k
    have pos : 0<flatNorm (coord.symm x) := by
      rw [← mass_coord,ContinuousLinearEquiv.apply_symm_apply]
      exact FlatCone.mass_pos hx
    let M := 3 / flatNorm (coord.symm x)
    have big : 2<M*flatNorm (coord.symm x) := by
      rw [show M*flatNorm (coord.symm x) = 3 from div_mul_cancel₀ _ pos.ne']
      norm_num
    let t := (P.a/(1:ℝ))^4
    let p := (t,min ((1:ℝ)^2/P.S) M)
    have sm := excessMatrix_smooth (w:=(p,x)) (show 0≤t by unfold t; positivity) pos j k
    have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => excessMatrix (p,y) j k) x :=
      sm.comp x (contDiffAt_const.prodMk contDiffAt_id)
    have cont := flatNorm_continuous.comp coord.symm.continuous
    refine (((contDiffAt_const (c:=t)).mul d).add (contDiffAt_const (c:=(1:Mat) j k))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const cont).mem_nhds pos,
      (isOpen_lt continuous_const (continuous_const.mul cont)).mem_nhds big] with y uy vy
    have e := congrArg (fun A : Mat => A j k) (annulus_factor P one_pos uy vy)
    simp only [one_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e
    exact sub_eq_iff_eq_add.mp e

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
