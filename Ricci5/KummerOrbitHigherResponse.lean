import Ricci5.KummerOrbitWeightedFirst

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
local instance instHigherResponseTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def relativeJet : List Labels → (Labels × C2 → E) → Labels × C2 → E
  | [], f => f
  | p :: l, f => paramDiff p (relativeJet l f)

theorem relativeJet_smooth (l : List Labels) {f : Labels × C2 → E} {z : Labels × C2}
    (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (relativeJet l f) z := by
  induction l with
  | nil => exact h
  | cons p l ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem relativeJet_germ (l : List Labels) {f g : Labels × C2 → E} {z : Labels × C2}
    (h : f =ᶠ[𝓝 z] g) : relativeJet l f =ᶠ[𝓝 z] relativeJet l g := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with w hw
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜:=ℝ) hw) (p,0)

abbrev CorrectionMap := Labels → SmoothPotentialTriple → SmoothPotentialTriple

def relativeField (T : CorrectionMap) (l : List Labels) (u : Labels) : ChartField :=
  fun b x => relativeJet l (chartView (solutionField T) b) (u,x)

def relativeSource (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : CorrectionMap) : List Labels → Labels → SourceField
  | [] => fun _ _ _ => 0
  | [p] => responseRhs M A T p
  | p :: q :: l => nextSource M A T (relativeField T (q :: l)) (relativeSource M A T (q :: l)) p

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : CorrectionMap} {d : ℝ}

theorem VariationData.relative_source_regular (data : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (joint : JointSmoothFamily M A T d) (l : List Labels)
    (b : ModeSite) (hb : CommonSite M (closedBall 0 d) b) (n : ℕ) :
    ParamRegular (d/2) n (chartView (relativeSource M A T l) b) := by
  have sx (z) (hz : z ∈ spatialDomain (d/2)) : ContDiffAt ℝ ∞ (chartView (solutionField T) b) z :=
    (joint b hb).1.contDiffAt ((spatialDomain_open _).mem_nhds hz)
  have pair (k : ℕ) := (ParamRegular.of_smooth (n:=k) (data.background_reg hd b)).prod
    (ParamRegular.of_smooth sx)
  have sym (k : ℕ) : ParamRegular (d/2) k (chartView (siteSymbol M A T) b) := by
    apply (pair k).post (q:=fun z => coupledSymbol z.1 z.2) (fun _ _ => coupledSymbol_smooth.contDiffAt)
    exact fun _ _ => rfl
  induction l generalizing n with
  | nil =>
    rw [relativeSource]
    exact ParamRegular.of_smooth (fun _ _ => contDiffAt_const (c:=(0:Fin 3 → Period)))
  | cons p l ih =>
    cases l with
    | nil =>
      rw [relativeSource]
      have v : ParamRegular (d/2) n (paramDiff p (b.background M A)) :=
        (ParamRegular.of_smooth (n:=n+1) (data.background_reg hd b)).2 p
      apply ((pair n).prod v).post (q:=tangentRhs) (fun _ _ => tangentRhs_smooth.contDiffAt)
      exact fun _ _ => rfl
    | cons q l =>
      rw [relativeSource]
      let G := fun z : (Fin 3 → Period) × (CoupledRows × ChartTriple) => z.1 - z.2.1 z.2.2
      have cg : ContDiff ℝ ∞ G :=
        contDiff_fst.sub ((contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_snd))
      have lo := ParamRegular.of_smooth (n:=n) (fun z hz => relativeJet_smooth (q::l) (sx z hz))
      apply (((ih (n+1)).2 p).prod (((sym (n+1)).2 p).prod lo)).post (q:=G) (fun _ _ => cg.contDiffAt)
      exact fun _ _ => rfl

theorem VariationData.relative_response (data : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (ct : JointCOne M A T d) (tan : TangentSystem M A T d)
    (smooth : SpatiallySmoothFamily M A T d) (mix : MixedFamily M A T d)
    (l : List Labels) (ne : l ≠ []) :
    ResponseLaw M A T d (relativeField T l) (relativeSource M A T l) := by
  have joint := data.joint_smooth hd ct tan smooth mix
  induction l with
  | nil => contradiction
  | cons p l ih =>
    cases l with
    | nil => rw [relativeSource];exact data.response hd ct tan smooth mix p
    | cons q l =>
      rw [relativeSource]
      exact (ih (by simp)).next data hd mix p (fun b hb =>
        (data.relative_source_regular hd joint (p::q::l) b hb 0).base)

end Ricci5.Kummer.Forms.IndependentMarking
