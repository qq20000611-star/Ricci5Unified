import Ricci5.KummerOrbitSlopeRegular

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
local instance instResponseStepTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


theorem ResponseLaw.next_closed (h : ResponseLaw M A T d Y R)
    {b : ModeSite} (hb : CommonSite M (closedBall 0 d) b)
    (reg : MixedJets (chartView Y b) (d/2)) {u : Labels} (hu : u ∈ ball (0:Labels) (d/2))
    (p : Labels) : RowsClosed (parameterField Y p u b) := by
  intro j x hx
  have sm (y) (hy : y ∈ modeBall) := contDiffAt_pi.mp
    (((reg.first (p,0)).sm u hu).contDiffAt (isOpen_ball.mem_nhds hy)) j
  refine ⟨sm x hx,?_,fderiv_const_apply _⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have hk := isCompact_closedBall x r
  have cl := distribution_closed_parameter (F:=chartView Y b) (isOpen_ball.mem_nhds hu) hk
    (fun z hz => reg.cOne.contDiffAt ((spatialDomain_open _).mem_nhds
      (show z ∈ spatialDomain (d/2) from ⟨hz.1,sub hz.2⟩))) j
    (fun v hv y hy => by
      have q := h.closed b hb v hv j y (sub hy)
      exact ⟨q.1.of_le (by simp),q.2.1⟩) p
  exact (cl.classical hk (fun y hy => (sm y (sub hy)).of_le (by simp))
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr))).2

theorem ResponseLaw.next (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (p : Labels)
    (src : ∀ b, CommonSite M (closedBall 0 d) b →
      MixedJets (chartView (nextSource M A T Y R p) b) (d/2)) :
    ResponseLaw M A T d (parameterField Y p) (nextSource M A T Y R p) := by
  have reg := fun b hb => h.mixed data hd mix (b:=b) hb
  refine ⟨fun u hu => FieldApprox.parameter (isOpen_ball.mem_nhds hu) h.approx
    (fun b hb z hz => (reg b hb).cOne.contDiffAt ((spatialDomain_open _).mem_nhds hz)) p,
    fun b hb _ hu => h.next_closed hb (reg b hb) hu p,
    fun b hb => (reg b hb).first (p,0),src,?_⟩
  intro b hb z hz
  have m := (spatialDomain_open _).mem_nhds hz
  have sym := data.symbol_jets hd mix b hb
  have l := h.moving_source hb sym hz (tendsto_const_nhds (x:=z))
    (tendsto_id (x:=stepFilter)) p
  have t := moving_quotient ((reg b hb).cOne.contDiffAt m) (tendsto_const_nhds (x:=z))
    (tendsto_id (x:=stepFilter)) p
  exact tendsto_nhds_unique ((siteSymbol M A T z.1 b z.2).continuous.continuousAt.tendsto.comp t) l


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Labels × C2 → E} {g : Labels × C2 → F} {n : ℕ}

def ParamRegular (d : ℝ) : ℕ → (Labels × C2 → E) → Prop
  | 0, f => MixedJets f d
  | k+1, f => MixedJets f d ∧ ∀ p, ParamRegular d k (paramDiff p f)

theorem ParamRegular.base (h : ParamRegular d n f) : MixedJets f d := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem ParamRegular.lower (h : ParamRegular d (n+1) f) : ParamRegular d n f := by
  induction n generalizing f with
  | zero => exact h.base
  | succ n ih => exact ⟨h.base,fun p => ih (h.2 p)⟩

theorem ParamRegular.of_smooth (h : ∀ z ∈ spatialDomain d, ContDiffAt ℝ ∞ f z) :
    ParamRegular d n f := by
  induction n generalizing f with
  | zero => exact MixedJets.of_smooth h
  | succ n ih =>
    exact ⟨MixedJets.of_smooth h,fun p => ih fun z hz =>
      ((h z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const⟩

theorem ParamRegular.congr {k : Labels × C2 → E} (h : ParamRegular d n f)
    (eq : EqOn k f (spatialDomain d)) : ParamRegular d n k := by
  have m : MixedJets k d := h.base.post (g:=id) (fun _ _ => contDiffAt_id) eq
  induction n generalizing f k with
  | zero => exact m
  | succ n ih =>
    refine ⟨m,fun p => ?_⟩
    have e : EqOn (paramDiff p k) (paramDiff p f) (spatialDomain d) :=
      fun z hz => DFunLike.congr_fun (eq.eventuallyEq_of_mem
        ((spatialDomain_open d).mem_nhds hz)).fderiv_eq (p,0)
    exact ih (h.2 p) e ((h.2 p).base.post (g:=id) (fun _ _ => contDiffAt_id) e)

theorem ParamRegular.prod (h : ParamRegular d n f) (k : ParamRegular d n g) :
    ParamRegular d n (fun z => (f z,g z)) := by
  induction n generalizing f g with
  | zero => exact h.base.prod k.base
  | succ n ih =>
    refine ⟨h.base.prod k.base,fun p => (ih (h.2 p) (k.2 p)).congr ?_⟩
    intro z hz
    exact DFunLike.congr_fun (((h.base.diff z hz).hasFDerivAt.prodMk
      (k.base.diff z hz).hasFDerivAt).fderiv) (p,0)

theorem ParamRegular.post (h : ParamRegular d n f) {q : E → F}
    (sm : ∀ z ∈ spatialDomain d, ContDiffAt ℝ ∞ q (f z))
    (eq : EqOn g (q ∘ f) (spatialDomain d)) : ParamRegular d n g := by
  induction n generalizing E F with
  | zero => exact h.base.post sm eq
  | succ n ih =>
    refine ⟨h.base.post sm eq,fun p => ?_⟩
    let G := fun r : E × E => fderiv ℝ q r.1 r.2
    have c (z) (hz : z ∈ spatialDomain d) : ContDiffAt ℝ ∞ G (f z,paramDiff p f z) := by
      have t := (sm z hz).fderiv_right (m:=∞) (by simp)
      exact (t.comp (f z,paramDiff p f z) contDiffAt_fst).clm_apply contDiffAt_snd
    apply ih (h.lower.prod (h.2 p)) (q:=G) c
    intro z hz
    unfold paramDiff
    rw [(eq.eventuallyEq_of_mem ((spatialDomain_open _).mem_nhds hz)).fderiv_eq,
      fderiv_comp _ ((sm z hz).differentiableAt (by simp)) (h.base.diff z hz)]
    rfl

end Ricci5.Kummer.Forms.IndependentMarking
