import Ricci5.KummerClippedPoisson
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.SpecificLimits.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scale-uniform nonlinear contraction has a unique fixed trace in
the Hilbert completion. The closed graph identifies precisely which
equation is solved before removing the truncation. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms Variational CanonicalForm CapMetric DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

abbrev TraceSpace (P : BackgroundScale) := Lp ℝ 2 (metricMeasure P)

def traceL2 (P : BackgroundScale) (f : KummerFunction) : TraceSpace P := by
  letI : IsFiniteMeasure (metricMeasure P) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  exact ((mongeLinear_smooth P f.contMDiff).continuous.memLp_of_hasCompactSupport
    (μ:=metricMeasure P) (p:=2) (HasCompactSupport.of_compactSpace _)).toLp _

theorem traceL2_ae (P : BackgroundScale) (f : KummerFunction) :
    ⇑(traceL2 P f)=ᵐ[metricMeasure P] mongeLinear P f := MemLp.coeFn_toLp _

theorem traceL2_dist_sq (P : BackgroundScale) (f g : KummerFunction) :
    (dist (traceL2 P g) (traceL2 P f))^2=
    ∫ x,(mongeLinear P g x-mongeLinear P f x)^2 ∂metricMeasure P := by
  rw [dist_eq_norm,←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (traceL2 P g) (traceL2 P f),traceL2_ae P g,traceL2_ae P f] with x hx hg hf
  simp only [hx,Pi.sub_apply,hg,hf,Real.inner_apply,pow_two]

def clipConstant (η : ℝ) := (2+4*cutoffDerivativeBound)*η

theorem clippedNext_trace_lipschitz (P : BackgroundScale) {η : ℝ} (hη : 0<η) (f g : KummerFunction) :
    dist (traceL2 P (clippedNext P η g)) (traceL2 P (clippedNext P η f)) ≤
      clipConstant η*dist (traceL2 P g) (traceL2 P f) := by
  have hM := cutoffDerivativeBound_spec.1
  have hK : 0≤clipConstant η := by dsimp [clipConstant]; positivity
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg hK dist_nonneg)).mp
  rw [mul_pow,traceL2_dist_sq,traceL2_dist_sq]
  exact clippedNext_contraction P hη f g

def clippedIteration (P : BackgroundScale) (η : ℝ) : ℕ → KummerFunction
  | 0 => iteratedPotential P 0
  | n+1 => clippedNext P η (clippedIteration P η n)

def clippedGraph (P : BackgroundScale) (η : ℝ) : Set (TraceSpace P × TraceSpace P) :=
  Set.range (fun f : KummerFunction => (traceL2 P f,traceL2 P (clippedNext P η f)))

theorem clipped_trace_limit (P : BackgroundScale) {η : ℝ} (hη : 0<η) (small : clipConstant η<1) :
    ∃ v : TraceSpace P, Tendsto (fun n => traceL2 P (clippedIteration P η n)) atTop (𝓝 v) ∧
      (v,v)∈closure (clippedGraph P η) := by
  let u (n : ℕ) := traceL2 P (clippedIteration P η n)
  have hM := cutoffDerivativeBound_spec.1
  have hk : 0≤clipConstant η := by dsimp [clipConstant]; positivity
  have step (n : ℕ) : dist (u (n+1)) (u (n+2))≤clipConstant η*dist (u n) (u (n+1)) :=
    clippedNext_trace_lipschitz P hη (clippedIteration P η (n+1)) (clippedIteration P η n)
  have geom (n : ℕ) : dist (u n) (u (n+1))≤dist (u 0) (u 1)*(clipConstant η)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (step n).trans ((mul_le_mul_of_nonneg_left ih hk).trans_eq ?_)
      rw [pow_succ]; ring
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (clipConstant η) _ small geom)
  refine ⟨v,hv,?_⟩
  have hs : Tendsto (fun n => u (n+1)) atTop (𝓝 v) := hv.comp (tendsto_add_atTop_nat 1)
  exact mem_closure_of_tendsto (hv.prodMk_nhds hs) (Eventually.of_forall fun n =>
    (show (u n,u (n+1))∈clippedGraph P η from ⟨clippedIteration P η n,rfl⟩))

private theorem graph_lipschitz_closure {X : Type*} [PseudoMetricSpace X] {G : Set (X × X)} {K : ℝ}
    (pairs : ∀ a∈G, ∀ b∈G, dist a.2 b.2≤K*dist a.1 b.1)
    {a b : X × X} (ha : a∈closure G) (hb : b∈closure G) : dist a.2 b.2≤K*dist a.1 b.1 := by
  have one (c : X × X) (hc : c∈G) :
      closure G ⊆ {p : X × X | dist c.2 p.2≤K*dist c.1 p.1} :=
    closure_minimal (fun p hp => pairs c hc p hp)
      (isClosed_le (continuous_const.dist continuous_snd) (continuous_const.mul (continuous_const.dist continuous_fst)))
  have two : closure G ⊆ {p : X × X | dist p.2 b.2≤K*dist p.1 b.1} :=
    closure_minimal (fun p hp => one p hp hb)
      (isClosed_le (continuous_snd.dist continuous_const) (continuous_const.mul (continuous_fst.dist continuous_const)))
  exact two ha

/-- No second trace in the completion solves the clipped equation. -/
theorem existsUnique_clipped_trace (P : BackgroundScale) {η : ℝ} (hη : 0<η) (small : clipConstant η<1) :
    ∃! v : TraceSpace P, (v,v)∈closure (clippedGraph P η) := by
  obtain ⟨v,_,hv⟩ := clipped_trace_limit P hη small
  refine ⟨v,hv,fun w hw => ?_⟩
  have pairs : ∀ p∈clippedGraph P η, ∀ q∈clippedGraph P η, dist p.2 q.2≤clipConstant η*dist p.1 q.1 := by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩; exact clippedNext_trace_lipschitz P hη g f
  have d : dist w v≤clipConstant η*dist w v := graph_lipschitz_closure pairs (a:=(w,w)) (b:=(v,v)) hw hv
  apply dist_eq_zero.mp
  by_contra hn
  have pos := lt_of_le_of_ne (dist_nonneg : 0≤dist w v) (Ne.symm hn)
  exact (not_lt_of_ge d) (by simpa only [one_mul] using (mul_lt_mul_of_pos_right small pos))

end Ricci5.Kummer.RealGeometry
