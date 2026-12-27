import Ricci5.KummerOrbitResponseLimit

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

variable {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {B : ι → C2 → F} {w : C2 → F}

theorem smooth_of_uniform_jets (all : ∀ n, UniformJetSup B n)
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall)
    {v : ℕ → ι} (cv : ∀ y ∈ modeBall, Tendsto (fun n => B (v n) y) atTop (𝓝 (w y))) :
    ContDiffOn ℝ ∞ w modeBall ∧ ∀ k, ∀ y ∈ modeBall,
      Tendsto (fun n => iteratedFDeriv ℝ k (B (v n)) y) atTop (𝓝 (iteratedFDeriv ℝ k w y)) := by
  suffices h : ∀ k : ℕ, ∀ y ∈ modeBall, ContDiffAt ℝ (↑k) w y ∧
      Tendsto (fun n => iteratedFDeriv ℝ k (B (v n)) y) atTop (𝓝 (iteratedFDeriv ℝ k w y)) from
    ⟨contDiffOn_infty.mpr fun k y hy => (h k y hy).1.contDiffWithinAt,fun k y hy => (h k y hy).2⟩
  intro k y hy
  have bd := all (k+1)
  obtain ⟨R,yr,lt⟩ := exists_between (show dist y 0 < 1/2 from mem_ball.mp hy)
  let U := ball (0:C2) R
  have op : IsOpen U := isOpen_ball
  have sub : U ⊆ modeBall := ball_subset_ball lt.le
  have yu : y ∈ U := mem_ball.mpr yr
  obtain ⟨L,lp,lip⟩ := bd.lip sm (R:=R) ⟨dist_nonneg.trans_lt yr,lt⟩
  have step (i : ℕ) (hi : i < k)
      (h : TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (B (v n)))
        (iteratedFDeriv ℝ i w) atTop U) :=
    lip_derivative_limit op lp (fun n a ha =>
      ((sm (v n)).contDiffAt (isOpen_ball.mem_nhds (sub ha))).differentiableAt_iteratedFDeriv
        (m:=i) (by exact_mod_cast (WithTop.coe_lt_top i))) (by
          intro n a ha b hb
          rw [fderiv_iteratedFDeriv,Function.comp_apply,Function.comp_apply,
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => C2) F).isometry.dist_eq]
          exact lip (i+1) hi (v n) a ha b hb) h
  have lim (i : ℕ) (hi : i ≤ k) :
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (B (v n)))
        (iteratedFDeriv ℝ i w) atTop U := by
    induction i with
    | zero =>
      apply lip_local_limit op lp (fun n => lip 0 hi (v n))
      intro a ha
      exact ((continuousMultilinearCurryFin0 ℝ C2 F).symm.continuous.tendsto _).comp (cv a (sub ha))
    | succ i ih =>
      apply lip_local_limit op lp (fun n => lip _ hi (v n))
      intro a ha
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => C2) F).symm.continuous.tendsto
        _).comp ((step i hi (ih (by omega))).2 a ha)
  refine ⟨?_,(lim k le_rfl).tendsto_at yu⟩
  have reg : ContDiffOn ℝ (↑k) w U := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn op.uniqueDiffOn).mpr
    constructor
    · intro i hi
      apply ContinuousOn.congr _ (iteratedFDerivWithin_of_isOpen i op)
      apply (lim i hi).continuousOn
      exact (Eventually.of_forall fun n a ha =>
        (((sm (v n)).contDiffAt (isOpen_ball.mem_nhds (sub ha))).continuousAt_iteratedFDeriv
          (by simp)).continuousWithinAt).frequently
    · intro i hi
      exact (step i hi (lim i hi.le)).1.congr (iteratedFDerivWithin_of_isOpen i op)
  exact reg.contDiffAt (op.mem_nhds yu)

theorem uniform_jet_closure {J : Type} {Z : J → C2 → F}
    (bd : ∀ n, UniformJetSup B n) (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall)
    (approx : ∀ j, ∃ v : ℕ → ι, ∀ y ∈ modeBall, Tendsto (fun n => B (v n) y) atTop (𝓝 (Z j y))) :
    (∀ j, ContDiffOn ℝ ∞ (Z j) modeBall) ∧ ∀ n, UniformJetSup Z n := by
  choose v hv using approx
  have reg (j) := smooth_of_uniform_jets bd sm (hv j)
  refine ⟨fun j => (reg j).1,?_⟩
  intro n r hr
  obtain ⟨D,dp,h⟩ := bd n r hr
  refine ⟨D,dp,?_⟩
  intro j l hs hl x hx
  have m := closedBall_subset_ball hr.2 hx
  obtain ⟨i,hi,_,u,hu,e⟩ := all_list_directions (reg j).1 l hs hl
  rw [e x m]
  have t := ((reg j).2 i x m).norm.pow 2
  have op (L : ContinuousMultilinearMap ℝ (fun _ : Fin i => C2) F) : ‖L u‖ ≤ ‖L‖ :=
    (L.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hu j)))
  refine (pow_le_pow_left₀ (norm_nonneg _) (op _) 2).trans (le_of_tendsto t ?_)
  filter_upwards with k
  have a : ‖iteratedFDeriv ℝ i (B (v j k)) x‖ ≤ Real.sqrt D := by
    apply multi_norm_of_unit_ball
    intro w hw
    obtain ⟨p,hp,le,b⟩ := smooth_direction_list isOpen_ball (sm (v j k)) w hw
    rw [b x m]
    exact Real.le_sqrt_of_sq_le (h _ p hp (le.trans_le hi) _ hx)
  exact (Real.le_sqrt (norm_nonneg _) dp).mp a
set_option synthInstance.maxHeartbeats 500000
local instance instSlopeRegularTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


variable {b : ModeSite}

def paramDiff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : Labels) (f : Labels × C2 → G) (z : Labels × C2) := fderiv ℝ f z (p,0)

theorem ResponseLaw.limit_reg (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b)
    (ha : a < d/2) (p : Labels) :
    let f := paramDiff p (chartView Y b)
    (∀ i : closedBall (0:Labels) a, ContDiffOn ℝ ∞ (fun x => f (i.val,x)) modeBall) ∧
      ∀ n, UniformJetSup (fun i : closedBall (0:Labels) a => fun x => f (i.val,x)) n := by
  intro f
  obtain ⟨a',lt,le⟩ := exists_between ha
  let _ := two_finite
  refine uniform_jet_closure (B:=fun i : SlopeIndex a' p => slopeSlice (chartView Y b) i)
    (fun n => (h.slope_estimate data hd mix hb le p n).2) (slopeSlice_regular (h.jets b hb) le) ?_
  intro j
  obtain ⟨s,_,sp,st⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have t : Tendsto s atTop stepFilter := tendsto_nhdsWithin_iff.mpr
    ⟨st,Eventually.of_forall fun i => (sp i).ne'⟩
  obtain ⟨φ,m,stay⟩ := Tendsto.subseq_mem
    (V:=fun _ => {t : ℝ | ∀ u ∈ closedBall (0:Labels) a, u+t • p ∈ closedBall (0:Labels) a'})
    (fun _ => slope_stays lt) t
  refine ⟨fun n => ⟨j.val,s (φ n),closedBall_subset_closedBall lt.le j.property,stay n j.val j.property⟩,?_⟩
  intro x hx
  have c := (h.cOne data hd mix hb).contDiffAt ((spatialDomain_open _).mem_nhds
    (show (j.val,x) ∈ spatialDomain (d/2) from ⟨closedBall_subset_ball ha j.property,hx⟩))
  have q := moving_quotient c (tendsto_const_nhds (x:=(j.val,x))) (t.comp m.tendsto_atTop) p
  exact q

theorem ResponseLaw.param_jets (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b) (p : Labels) :
    SpatialJets (paramDiff p (chartView Y b)) (d/2) := by
  let _ := two_finite
  have sm (u : Labels) (hu : u ∈ ball (0:Labels) (d/2)) :
      ContDiffOn ℝ ∞ (fun x => paramDiff p (chartView Y b) (u,x)) modeBall := by
    obtain ⟨r,lt,hr⟩ := exists_between (mem_ball.mp hu)
    exact (h.limit_reg data hd mix hb hr p).1 ⟨u,ball_subset_closedBall (mem_ball.mpr lt)⟩
  have c := h.cOne data hd mix hb
  refine ⟨sm,local_jet_continuous (f:=paramDiff p (chartView Y b)) ?_ sm
    (fun a ha => (h.limit_reg data hd mix hb ha p).2)⟩
  intro z hz
  exact (((c.contDiffAt ((spatialDomain_open _).mem_nhds hz)).fderiv_right
    (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt


theorem mixed_of_param {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Labels × C2 → G} (h : SpatialJets f d)
    (df : ∀ z ∈ spatialDomain d, DifferentiableAt ℝ f z)
    (par : ∀ p, SpatialJets (paramDiff p f) d) : MixedJets f d := by
  refine ⟨df,h,?_⟩
  rintro ⟨p,v⟩
  have sm : ContDiff ℝ ∞ (fun q : G × G => q.1+q.2) := contDiff_fst.add contDiff_snd
  apply ((par p).prod (h.direction v)).post (g:=fun q => q.1+q.2) (fun _ _ => sm.contDiffAt)
  rintro ⟨u,x⟩ hx
  have i : HasFDerivAt (fun y => (u,y)) (ContinuousLinearMap.inr ℝ Labels C2) x :=
    (hasFDerivAt_const u x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have e : spaceDiff v f (u,x) = fderiv ℝ f (u,x) (0,v) :=
    DFunLike.congr_fun (((df (u,x) hx).hasFDerivAt.comp x i).fderiv) v
  change fderiv ℝ f (u,x) (p,v) = fderiv ℝ f (u,x) (p,0) + spaceDiff v f (u,x)
  rw [e,←map_add]
  simp

theorem ResponseLaw.mixed (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d) (hb : CommonSite M (closedBall 0 d) b) :
    MixedJets (chartView Y b) (d/2) :=
  mixed_of_param (h.jets b hb)
    (fun _ hz => ((h.cOne data hd mix hb).contDiffAt
      ((spatialDomain_open _).mem_nhds hz)).differentiableAt one_ne_zero)
    (h.param_jets data hd mix hb)

end Ricci5.Kummer.Forms.IndependentMarking
