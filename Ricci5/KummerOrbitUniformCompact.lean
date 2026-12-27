import Ricci5.KummerOrbitUniformStep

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

set_option synthInstance.maxHeartbeats 600000
local instance instUniformCompactTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem UniformJetSup.mass {B : ι → C2 → E} (h : UniformJetSup B n)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x) : UniformMass B n := by
  intro r hr
  obtain ⟨A,ap,bd⟩ := h r hr
  have hk := isCompact_closedBall (0:C2) r
  refine ⟨∫ _ in closedBall (0:C2) r, A ∂windowHaar,integral_nonneg (fun _ => ap),?_⟩
  intro i l hs len
  apply setIntegral_mono_on (mass_integrable hk (χ:=1) continuous_const
    (fun x hx => jet_smooth l (sm i x (closedBall_subset_ball hr.2 hx))))
    (integrableOn_const (hk.measure_lt_top.ne)) hk.measurableSet
  intro x hx
  simpa only [Pi.one_apply,one_pow,one_mul] using bd i l hs len x hx

variable [TopologicalSpace ι] [CompactSpace ι] {B : ι → C2 → E}

theorem uniform_zero (h : ContinuousOn (fun z : ι × C2 => B z.1 z.2) (univ ×ˢ modeBall)) :
    UniformJetSup B 0 := by
  intro r hr
  have cp := (isCompact_univ (X:=ι)).prod (isCompact_closedBall (0:C2) r)
  obtain ⟨D,bd⟩ := cp.bddAbove_image ((h.mono (prod_mono (Subset.refl _) (closedBall_subset_ball hr.2))).norm.pow 2)
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  intro i l _ len x hx
  have e : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  exact le_max_of_le_right (bd ⟨(i,x),⟨mem_univ _,hx⟩,rfl⟩)

theorem InteriorSystem.of_compact {P : ι → C2 → CoupledRows} {Z : ι → C2 → ChartTriple}
    (reg : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (P i) x)
    (cl : ∀ i, RowsClosed (Z i))
    (neg : ∀ i x, x ∈ modeBall → coupledNegative (P i x))
    (ct : ContinuousOn (fun z : ι × C2 => tripleJet (P z.1) z.2) (univ ×ˢ modeBall)) :
    InteriorSystem P Z := by
  refine ⟨reg,cl,?_⟩
  intro r hr
  have sub : closedBall (0:C2) r ⊆ modeBall := closedBall_subset_ball hr.2
  have cp := (isCompact_univ (X:=ι)).prod (isCompact_closedBall (0:C2) r)
  refine ⟨_,cp.image_of_continuousOn (ct.mono (prod_mono (Subset.refl _) sub)),?_,?_⟩
  · rintro _ ⟨⟨i,x⟩,hx,rfl⟩
    exact neg i x (sub hx.2)
  · exact fun i x hx => ⟨(i,x),⟨mem_univ _,hx⟩,rfl⟩

theorem all_list_directions {N : ℕ} {f : C2 → E} (h : ContDiffOn ℝ ∞ f modeBall)
    (l : List C2) (hs : Short l) (hl : l.length ≤ N) :
    ∃ n : ℕ, n ≤ N ∧ n = l.length ∧ ∃ v : Fin n → C2, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ x ∈ modeBall, jetList l f x = iteratedFDeriv ℝ n f x v := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0,by omega,rfl,0,by simp,fun _ _ => (iteratedFDeriv_zero_apply _).symm⟩
  | append_singleton l w ih =>
    have sh : Short l := fun z hz => hs z (List.mem_append_left _ hz)
    have len : l.length < N := by simp at hl;omega
    obtain ⟨n,_,en,v,hv,e⟩ := ih sh len.le
    refine ⟨n+1,by omega,by simp [en],Fin.cons w v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hs w (by simp)
      | succ i => simpa using hv i
    intro x hx
    have eq : jetList l f =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ n f y v :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ modeBall from isOpen_ball.mem_nhds hx)
        fun y hy => e y hy
    have d := (h.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m:=n) (by exact_mod_cast (WithTop.coe_lt_top n))
    rw [d.iteratedFDeriv_succ_apply_left',Fin.tail_cons,Fin.cons_zero,jet_append]
    exact DFunLike.congr_fun eq.fderiv_eq w


theorem uniform_of_continuous_jets (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall)
    (ct : ∀ k ≤ n, ContinuousOn (fun z : ι × C2 => iteratedFDeriv ℝ k (B z.1) z.2)
      (univ ×ˢ modeBall)) : UniformJetSup B n := by
  intro r hr
  have sub : closedBall (0:C2) r ⊆ modeBall := closedBall_subset_ball hr.2
  have cp := (isCompact_univ (X:=ι)).prod (isCompact_closedBall (0:C2) r)
  have bounds (k : ℕ) (hk : k ≤ n) := cp.bddAbove_image
    (((ct k hk).mono (prod_mono (Subset.refl _) sub)).norm.pow 2)
  choose D bd using bounds
  let d := fun k : Fin (n+1) => max 0 (D k.val (by omega))
  refine ⟨∑ k, d k,Finset.sum_nonneg (fun _ _ => le_max_left _ _),?_⟩
  intro i l hs hl x hx
  obtain ⟨m,hm,_,v,hv,e⟩ := all_list_directions (sm i) l hs hl
  rw [e x (sub hx)]
  have op (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => C2) E) : ‖L v‖ ≤ ‖L‖ :=
    (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hv j)))
  refine (pow_le_pow_left₀ (norm_nonneg _) (op _) 2).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f:=d) (fun _ _ => le_max_left _ _)
    (Finset.mem_univ (⟨m,by omega⟩ : Fin (n+1))))
  exact le_max_of_le_right (bd m hm ⟨(i,x),⟨mem_univ _,hx⟩,rfl⟩)


abbrev JointDirections (a : ℝ) :=
  (closedBall (0:Labels) a) × (closedBall (0:Labels × C2) 1)

def familyTangent (F : Labels × C2 → E) {a : ℝ} (i : JointDirections a) (x : C2) :=
  fderiv ℝ F (i.1.val,x) i.2.val

theorem tangent_mass_zero {a d : ℝ} (ha : a < d/2) {F : Labels × C2 → E}
    (h : ContDiffOn ℝ 1 F (ball (0:Labels) (d/2) ×ˢ modeBall))
    (s : ∀ u ∈ ball (0:Labels) (d/2), SmoothSlice F u) :
    UniformMass (fun i : JointDirections a => familyTangent F i) 0 := by
  have sub (i : JointDirections a) := closedBall_subset_ball ha i.1.property
  refine UniformJetSup.mass (uniform_zero ?_) (fun i x hx =>
    ((s _ (sub i)).first i.2.val).contDiffAt (isOpen_ball.mem_nhds hx))
  intro z hz
  have e : (z.1.1.val,z.2) ∈ ball (0:Labels) (d/2) ×ˢ modeBall := ⟨sub _,hz.2⟩
  have t := ((h.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds e)).fderiv_right
    (m:=0) (by norm_num)).continuousAt
  have q : ContinuousAt (fun w : JointDirections a × C2 => (w.1.1.val,w.2)) z := by fun_prop
  have v : ContinuousAt (fun w : JointDirections a × C2 => w.1.2.val) z := by fun_prop
  exact ((t.comp (f:=fun w : JointDirections a × C2 => (w.1.1.val,w.2)) q).clm_apply v).continuousWithinAt

def TangentMassFamily (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    let F := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    ∀ a < d/2, UniformMass (fun i : JointDirections a => familyTangent X i) 0 ∧
      UniformMass (fun i : JointDirections a => familyTangent F i) 0 ∧
      ∀ p q : C2, UniformMass (fun i : JointDirections a =>
        familyTangent (fun z => tripleMetric (F z) p q) i) 0

theorem JointCOne.tangent_mass {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ}
    (h : JointCOne M A T d) (s : SpatiallySmoothFamily M A T d) : TangentMassFamily M A T d := by
  intro b active X F a ha
  obtain ⟨cx,cf,cg⟩ := h b active
  exact ⟨tangent_mass_zero ha cx (fun u hu => (s b active u hu).1),
    tangent_mass_zero ha cf (fun u hu => (s b active u hu).2.1),
    fun p q => tangent_mass_zero ha (cg p q) (fun u hu => (s b active u hu).2.2 p q)⟩


def CorrectionMassFamily (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    ∀ a < d/2, let B := fun i : closedBall (0:Labels) a => b.correction (correctionOrbit T i.val)
    UniformJetSup B 3 ∧ UniformMass B 3

set_option maxHeartbeats 260000 in
theorem SpatiallySmoothFamily.correction_mass {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ} (hd : 0 < d)
    (s : SpatiallySmoothFamily M A T d)
    (jets : ∀ b : ModeSite, ∀ i : ℕ, i ≤ 3 → ContinuousOn (fun z : Labels × C2 =>
      iteratedFDeriv ℝ i (b.correction (correctionOrbit T z.1)) z.2)
        (closedBall (0:Labels) d ×ˢ modeBall)) : CorrectionMassFamily M T d := by
  intro b active a ha B
  have sm (i : closedBall (0:Labels) a) : ContDiffOn ℝ ∞ (B i) modeBall :=
    (s b active _ (closedBall_subset_ball ha i.property)).1.smooth
  have sup : UniformJetSup B 3 := by
    refine uniform_of_continuous_jets (B:=B) (n:=3) sm ?_
    intro k hk
    have c : Continuous (fun z : (closedBall (0:Labels) a) × C2 => (z.1.val,z.2)) := by fun_prop
    exact (jets b k hk).comp (f:=fun z : (closedBall (0:Labels) a) × C2 => (z.1.val,z.2)) c.continuousOn (fun z hz =>
      ⟨closedBall_subset_closedBall (by linarith : a ≤ d) z.1.property,hz.2⟩)
  exact ⟨sup,sup.mass (fun i _ hx => (sm i).contDiffAt (isOpen_ball.mem_nhds hx))⟩

open scoped Matrix.Norms.Operator
theorem uniform_interior_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S G : ℕ → ℝ, (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
    0 ≤ W ∧ 0 ≤ Y ∧ 0 ≤ N ∧ 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ u, (M u).atlas = P) ∧
      EnergyLipschitz M T (closedBall (0:Labels) (d/4)) ∧
      CorrectionContinuous T (closedBall (0:Labels) (d/4)) ∧
      (∀ y : Resolved, ∃ b : ModeSite, y ∈ b.region ∧
        ∀ v ∈ closedBall (0:Labels) (d/4), b.active (M v)) ∧
      ExactContinuous M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) ∧
      (∀ b : ModeSite, ∀ i : ℕ, i ≤ 3 → ContinuousOn (fun z : Labels × C2 =>
        iteratedFDeriv ℝ i (b.correction (correctionOrbit T z.1)) z.2)
          (closedBall (0:Labels) (d/4) ×ˢ modeBall)) ∧
      ExactJets M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) ∧
      (∃ b, CommonCover M (closedBall (0:Labels) (d/4)) b ∧
        GlobalSecants M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) b ∧
        IntegratedSecants M (fun v => normalizer (R^8) (p+v)) T (closedBall (0:Labels) (d/4)) b) ∧
      ChordCauchy M T (closedBall (0:Labels) (d/4)) ∧
      (∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) (d/4), b.active (M u)) →
        ∃ X : Labels → b.Ltwo,
          (∀ u ∈ closedBall (0:Labels) (d/4), b.reads (X u) (correctionOrbit T u)) ∧
          UniformChords X (closedBall (0:Labels) (d/4)) ∧
          ContDiffOn ℝ 1 X (ball (0:Labels) (d/4))) ∧
      VariationData M (fun v => normalizer (R^8) (p+v)) T P (closedBall (0:Labels) (d/4)) ∧
      JointCOne M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      TangentSystem M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      CoupledFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      SobolevFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      SpatiallySmoothFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      CorrectionMassFamily M T (d/4) ∧
      TangentMassFamily M (fun v => normalizer (R^8) (p+v)) T (d/4) ∧
      (∀ u ∈ ball (0:Labels) (d/2), ContDiffAt ℝ ∞ (observedFrame R ∘ M) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (observedFrame R ∘ M) u‖ ≤ G n) ∧
      (∀ u ∈ ball (0:Labels) (d/2),
        let A := fun v => normalizer (R^8) (p+v)
        let seq := fun n : ℕ => (T u)^[n] originTriple
        JointInputs M u ∧ JointModel M A u ∧
        SmoothComparison M A u seq (fun v => (M v).scaledFrame) (R^8) θ Y N ∧
        SmoothComparison M A u seq (fun v => (M v).approximateTriple (A v)) (R^8) θ B W) ∧
      (∀ u ∈ ball (0:Labels) d,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer (R^8) (p+z)) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (forwardShift (R^8) p - id) u‖ ≤ S n * (R^8)^4) ∧
        (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    spatially_smooth_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,tan,coupled,sob,spatial,obs,joint,sol,coord⟩ := fam R hr p band
  exact ⟨s,M,P,T,atlas,en,cv,sites,fields,jets,exactJets,cover,cc,ltwo,data,cOne,
    tan,coupled,sob,spatial,spatial.correction_mass (by positivity) jets,cOne.tangent_mass spatial,obs,joint,sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking


