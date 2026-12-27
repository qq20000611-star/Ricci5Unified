import Ricci5.KummerOrbitClassicalPatch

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def atlasLimit (M : IndependentMarking) (u : ℕ → SmoothPotentialTriple) (y : Resolved) :=
  orbitLimit u (M.atlas.frame y)

theorem EnergySolution.canonical {M : IndependentMarking} {A : Mat} {a K q D : ℝ}
    {u : ℕ → SmoothPotentialTriple} {X : Resolved → ChartTriple}
    (h : M.EnergySolution A a K q D u X) :
    M.EnergySolution A a K q D u (M.atlasLimit u) := by
  have eq : X =ᵐ[flatMeasure] M.atlasLimit u := by
    filter_upwards [h.convergence] with y hy
    exact hy.1.limUnder_eq.symm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i w hw f
    have e : (fun y => let F := M.atlas.frame y
                       framePair F (X y i) (exactTest w F.index F.parameter.val)) =ᵐ[flatMeasure] f :=
      eq.mono fun y hy => by simp only [f,hy]
    obtain ⟨integ,zero⟩ := h.closed i w hw
    exact ⟨integ.congr e,(integral_congr_ae e).symm.trans zero⟩
  · intro i j f
    have e : (fun y => let F := M.atlas.frame y
                       framePair F (X y i) (M.markedTest (component j) F.index F.parameter.val)) =ᵐ[flatMeasure] f :=
      eq.mono fun y hy => by simp only [f,hy]
    obtain ⟨integ,zero⟩ := h.moments i j
    exact ⟨integ.congr e,(integral_congr_ae e).symm.trans zero⟩
  · filter_upwards [h.equation,eq] with y hy e
    rwa [←e]
  · filter_upwards [h.weight,eq] with y hy e
    rwa [←e]
  · filter_upwards [h.convergence,eq] with y hy e
    rwa [←e]
  intro n f
  have e : (fun y => M.frameDensity y (X y - frameExact (u n) (M.atlas.frame y))) =ᵐ[flatMeasure] f :=
    eq.mono fun y hy => by simp only [f,hy]
  obtain ⟨nn,integ,bd⟩ := h.energy n
  exact ⟨(nn.and e).mono fun _ h => h.1.trans_eq h.2,integ.congr e,
    (integral_congr_ae e).symm.trans_le bd⟩

structure PointwiseSolution (M : IndependentMarking) (A : Mat) (a K q D H : ℝ)
    (u : ℕ → SmoothPotentialTriple) : Prop where
  energy : M.EnergySolution A a K q D u (M.atlasLimit u)
  convergence : ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F
  equation : ∀ y, M.FrameSolution A y (M.atlasLimit u y)
  weight : ∀ y, 0 ≤ M.frameDensity y (M.atlasLimit u y) ∧
    physicalWeight a y ^ 2 * M.frameDensity y (M.atlasLimit u y) ≤ (K*errorSize a)^2
  regular : ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t E : ℝ),
    i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
    closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧ ClassicalPatch i o r t E u
  cap : ∀ y ∈ capZone, ∃ (b : Tip) (s : Bool) (p : affineDomain),
    chartParam b s p = y ∧ ‖p.val.1‖ ≤ 1 ∧ radiusSq p.val < (3*coreRadius/4)^2 ∧
    ClassicalPatch (.cap b s) p.val (1/64) (1/64*radiusAt a y^2) (H*localError a y) u

theorem pointwise_solution {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {g : GaugeMetric} {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple} {X : Resolved → ChartTriple}
    (step : ∀ n, M.SolvesBalanceStep g A (u n) (u (n+1)))
    (stay : ∀ n, M.WeightedEnergyBall a K (u n)) (patches : M.OrbitPatches u)
    (cap : M.CapOrbitJets u a (1/64) H) (lim : M.EnergySolution A a K q D u X) :
    M.PointwiseSolution A a K q D H u := by
  have cv : ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F :=
    fun F => patches.all_frames (lim.convergence.mono fun y hy => ⟨X y,hy.1⟩) F
  refine ⟨lim.canonical,cv,fun y => M.frame_solution_of_limit hn u step
    (tendsto_pi_nhds.mp (cv (M.atlas.frame y)).limit),?_,?_,?_⟩
  · intro y
    have hy := (cv (M.atlas.frame y)).limit
    refine ⟨?_,M.frameDensity_weight stay hy⟩
    apply ge_of_tendsto ((M.frameDensity_cont y).continuousAt.tendsto.comp hy)
    exact Eventually.of_forall fun n => M.tripleEnergy_nonneg h (u n).val y
  · intro y
    obtain ⟨i,inst,o,r,t,E,e,hr,ht,dom,reg⟩ := patches y
    exact ⟨i,inst,o,r,t,E,e,hr,ht,dom,classical_patch cv i o dom reg⟩
  intro y hy
  obtain ⟨b,side,p,inst,eq,hp,hs,dom,reg⟩ := cap y hy
  exact ⟨b,side,p,eq,hp,hs,classical_patch cv _ _ dom (fun n => reg (n+1))⟩

theorem prescribed_pointwise_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H : ℝ, 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let q := 4*(K*gain a)^2
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        q < 1/16 ∧
        ∃ (T : SmoothPotentialTriple → SmoothPotentialTriple),
          (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep (RealGeometry.smoothMetric P) A α γ) ∧
          (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple)) ∧
          (M u).OrbitPatches (fun n => T^[n] originTriple) ∧
          (M u).CapOrbitJets (fun n => T^[n] originTriple) a (1/64) H ∧
          (M u).PointwiseSolution A a K q (4*(L*R^60)) H (fun n => T^[n] originTriple) := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_weak_patches hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,M,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,hn,periods,q,T,X,eq,stay,patches,cap,lim⟩ := info u hu
  refine ⟨h,hn,periods,q,T,eq,stay,patches,cap,
    pointwise_solution h hn (g:=RealGeometry.smoothMetric P) ?_ stay patches cap lim⟩
  intro n
  apply (eq _ _).mp
  rw [iterate_succ_apply']

end Ricci5.Kummer.Forms.IndependentMarking
