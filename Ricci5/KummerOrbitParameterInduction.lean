import Ricci5.KummerOrbitResponseStep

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
local instance instParameterInductionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


variable {n : ℕ}

theorem ResponseLaw.regular (h : ResponseLaw M A T d Y R)
    (data : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (mix : MixedFamily M A T d)
    (sym : ∀ b, CommonSite M (closedBall 0 d) b →
      ParamRegular (d/2) n (chartView (siteSymbol M A T) b))
    (src : ∀ b, CommonSite M (closedBall 0 d) b → ParamRegular (d/2) n (chartView R b)) :
    ∀ b, CommonSite M (closedBall 0 d) b → ParamRegular (d/2) n (chartView Y b) := by
  induction n generalizing Y R with
  | zero => exact fun _ hb => h.mixed data hd mix hb
  | succ n ih =>
    have sy := fun b hb => (sym b hb).lower
    have lo := ih h sy (fun b hb => (src b hb).lower)
    intro b hb
    refine ⟨lo b hb |>.base,fun p => ?_⟩
    have rhs (t) (ht : CommonSite M (closedBall 0 d) t) :
        ParamRegular (d/2) n (chartView (nextSource M A T Y R p) t) := by
      let G := fun z : (Fin 3 → Period) × (CoupledRows × ChartTriple) => z.1 - z.2.1 z.2.2
      have cg : ContDiff ℝ ∞ G :=
        contDiff_fst.sub ((contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_snd))
      apply (((src t ht).2 p).prod (((sym t ht).2 p).prod (lo t ht))).post
        (q:=G) (fun _ _ => cg.contDiffAt)
      exact fun _ _ => rfl
    have step := h.next data hd mix p (fun t ht => (rhs t ht).base)
    exact ih step sy rhs b hb

theorem VariationData.parameter_orders (data : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (ct : JointCOne M A T d) (tan : TangentSystem M A T d)
    (smooth : SpatiallySmoothFamily M A T d) (mix : MixedFamily M A T d) (n : ℕ) :
    ∀ b, CommonSite M (closedBall 0 d) b →
      ParamRegular (d/2) n (chartView (solutionField T) b) := by
  induction n with
  | zero => exact fun b hb => (mix b hb).2.1
  | succ n ih =>
    have pair (b) (hb : CommonSite M (closedBall 0 d) b) :=
      (ParamRegular.of_smooth (n:=n) (data.background_reg hd b)).prod (ih b hb)
    have sym (b) (hb : CommonSite M (closedBall 0 d) b) :
        ParamRegular (d/2) n (chartView (siteSymbol M A T) b) := by
      apply (pair b hb).post (q:=fun z => coupledSymbol z.1 z.2)
        (fun _ _ => coupledSymbol_smooth.contDiffAt)
      exact fun _ _ => rfl
    intro b hb
    refine ⟨(ih b hb).base,fun p => ?_⟩
    have rhs (t) (ht : CommonSite M (closedBall 0 d) t) :
        ParamRegular (d/2) n (chartView (responseRhs M A T p) t) := by
      have v : ParamRegular (d/2) n (paramDiff p (t.background M A)) :=
        ParamRegular.of_smooth fun z hz =>
          ((data.background_reg hd t z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
      apply ((pair t ht).prod v).post (q:=tangentRhs) (fun _ _ => tangentRhs_smooth.contDiffAt)
      exact fun _ _ => rfl
    exact (data.response hd ct tan smooth mix p).regular data hd mix sym rhs b hb


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Labels × C2 → E} {p : Labels}

theorem LineLaw.strict (h : LineLaw f g p d) (cg : ContinuousOn g (spatialDomain d))
    {u : Labels} (hu : u ∈ ball (0:Labels) d) {x : C2} (hx : x ∈ modeBall) :
    Tendsto (fun z : Labels × ℝ => z.2⁻¹ • (f (z.1+z.2 • p,x)-f (z.1,x)))
      (𝓝 u ×ˢ stepFilter) (𝓝 (g (u,x))) := by
  have m : (u,x) ∈ spatialDomain d := ⟨hu,hx⟩
  have c := (cg.continuousAt ((spatialDomain_open _).mem_nhds m)).comp
    (f:=fun y => (y,x)) (continuousAt_id.prodMk_nhds continuousAt_const)
  have l : Tendsto Prod.fst (𝓝 u ×ˢ stepFilter) (𝓝 u) := tendsto_fst
  have t : Tendsto Prod.snd (𝓝 u ×ˢ stepFilter) (𝓝[≠] (0:ℝ)) := tendsto_snd
  have k : Tendsto (fun z : Labels × ℝ => z.1+z.2 • p) (𝓝 u ×ˢ stepFilter) (𝓝 u) := by
    simpa using l.add ((t.mono_right nhdsWithin_le_nhds).smul_const p)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨r,rp,bd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((c.eventually (ball_mem_nhds _ (half_pos ep))).and (isOpen_ball.eventually_mem hu))
  filter_upwards [l.eventually (closedBall_mem_nhds _ rp),k.eventually (closedBall_mem_nhds _ rp),
    t.eventually self_mem_nhdsWithin] with z h₀ h₁ ne
  have a (s) (hs : s ∈ segment ℝ 0 z.2) : z.1+s • p ∈ closedBall u r := by
    obtain ⟨α,β,ha,hb,e,rfl⟩ := hs
    have b := convex_closedBall u r h₀ h₁ ha hb e
    rw [show z.1+(α • (0:ℝ)+β • z.2) • p = α • z.1 + β • (z.1+z.2 • p) by
      simp only [mul_zero,zero_add,smul_add,←add_assoc,←add_smul,e,one_smul,smul_eq_mul,mul_smul]]
    exact b
  have q := (convex_segment (0:ℝ) z.2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun s : ℝ => f (z.1+s • p,x)-s • g (u,x))
    (f':=fun s : ℝ => g (z.1+s • p,x)-g (u,x)) (C:=ε/2) (by
      intro s hs
      have j : HasDerivAt (fun t : ℝ => t • g (u,x)) (g (u,x)) s := by
        simpa using (hasDerivAt_id' s).smul_const (g (u,x))
      exact ((h z.1 s (bd (a s hs)).2 x hx).sub j).hasDerivWithinAt)
    (fun s hs => by rw [←dist_eq_norm]; exact (mem_ball.mp (bd (a s hs)).1).le)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have nz : z.2 ≠ 0 := ne
  simp only [zero_smul,add_zero,sub_zero] at q
  rw [dist_eq_norm,←inv_smul_smul₀ nz (g (u,x)),←smul_sub,norm_smul,norm_inv,
    inv_mul_lt_iff₀ (norm_pos_iff.mpr nz),sub_right_comm]
  exact q.trans_lt ((mul_lt_mul_of_pos_right (half_lt_self ep) (norm_pos_iff.mpr nz)).trans_eq
    (mul_comm _ _))


theorem MixedJets.spatial_step (h : MixedJets f d) (v : C2) :
    MixedJets (spaceDiff v f) d ∧ ∀ p, EqOn (paramDiff p (spaceDiff v f))
      (spaceDiff v (paramDiff p f)) (spatialDomain d) := by
  have a := h.space.direction v
  have b (p : Labels) : SpatialJets (spaceDiff v (paramDiff p f)) d :=
    (h.first (p,0)).direction v
  have t (z : Labels × C2) (hz : z ∈ spatialDomain d) (p : Labels) :=
    ((h.line p).direction h.space (h.first (p,0)) v).strict (b p).continuous hz.1 hz.2
  have eq (p) : EqOn (paramLine (spaceDiff v f) p) (spaceDiff v (paramDiff p f)) (spatialDomain d) := by
    intro z hz
    have l : HasLineDerivAt ℝ (fun u => spaceDiff v f (u,z.2))
        (spaceDiff v (paramDiff p f) z) z.1 p :=
      hasLineDerivAt_iff_tendsto_slope_zero.mpr ((t z hz p).comp
        (tendsto_const_nhds.prodMk tendsto_id))
    exact l.lineDeriv
  have q (z) (hz : z ∈ spatialDomain d) : StrictLines (fun u => spaceDiff v f (u,z.2)) z.1 := by
    intro p
    change Tendsto _ _ (𝓝 (paramLine (spaceDiff v f) p z))
    rw [eq p hz]
    exact t z hz p
  have c := joint_of_lines a q (fun p => (b p).continuous.congr (eq p))
  have df (z) (hz : z ∈ spatialDomain d) :=
    (c.contDiffAt ((spatialDomain_open d).mem_nhds hz)).differentiableAt one_ne_zero
  have comm (p) : EqOn (paramDiff p (spaceDiff v f)) (spaceDiff v (paramDiff p f)) (spatialDomain d) := by
    intro z hz
    have l : HasLineDerivAt ℝ (fun u => spaceDiff v f (u,z.2))
        (paramDiff p (spaceDiff v f) z) z.1 p := by
      apply hasLineDerivAt_iff_tendsto_slope_zero.mpr
      exact moving_quotient (c.contDiffAt ((spatialDomain_open d).mem_nhds hz))
        (tendsto_const_nhds (x:=z)) (tendsto_id (x:=stepFilter)) p
    exact l.lineDeriv.symm.trans (eq p hz)
  exact ⟨mixed_of_param a df (fun p => (b p).post (g:=id) (fun _ _ => contDiffAt_id) (comm p)),comm⟩

theorem ParamRegular.spatial (h : ParamRegular d n f) (v : C2) :
    ParamRegular d n (spaceDiff v f) := by
  induction n generalizing f with
  | zero => exact (h.base.spatial_step v).1
  | succ n ih =>
    obtain ⟨reg,comm⟩ := h.base.spatial_step v
    exact ⟨reg,fun p => (ih (h.2 p)).congr (comm p)⟩

theorem ParamRegular.joint (h : ParamRegular d n f) :
    ContDiffOn ℝ (↑(n+1 : ℕ)) f (spatialDomain d) := by
  induction n generalizing f with
  | zero => simpa using h.base.cOne
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen (spatialDomain_open d)]
    refine ⟨fun z hz => (h.base.diff z hz).differentiableWithinAt,by simp,?_⟩
    apply contDiffOn_clm_apply.mpr
    rintro ⟨p,v⟩
    apply ((ih (h.2 p)).add (ih (h.lower.spatial v))).congr
    rintro ⟨u,x⟩ hx
    have i : HasFDerivAt (fun y => (u,y)) (ContinuousLinearMap.inr ℝ Labels C2) x :=
      (hasFDerivAt_const u x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
    have e : spaceDiff v f (u,x) = fderiv ℝ f (u,x) (0,v) :=
      DFunLike.congr_fun (((h.base.diff (u,x) hx).hasFDerivAt.comp x i).fderiv) v
    change fderiv ℝ f (u,x) (p,v) = fderiv ℝ f (u,x) (p,0) + spaceDiff v f (u,x)
    rw [e,←map_add]
    simp

end Ricci5.Kummer.Forms.IndependentMarking
