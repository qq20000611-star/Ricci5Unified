import Ricci5.KummerOrbitParameterSites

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


open scoped Matrix.Norms.Operator
variable {M : Labels → IndependentMarking} {P : BackgroundScale}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
    {p : Labels} {s : Tip → Bool} {R K L H θ J B Z D W Y N : ℝ}

theorem cap_atlas_eq {m n : IndependentMarking} (eq : m.atlas = n.atlas)
    {w : OrbitSeq} {a r c : ℝ} (cap : m.CapOrbitJets w a r c) : n.CapOrbitJets w a r c := by
  unfold CapOrbitJets zoomDomain activeChart at *
  rwa [←eq]

theorem win_atlas_eq {m n : IndependentMarking} (eq : m.atlas = n.atlas)
    {w : SmoothPotentialTriple} {c : ℝ} (win : m.WindowBounds w c) : n.WindowBounds w c := by
  unfold WindowBounds zoomDomain activeChart at *
  rwa [←eq]

theorem shared_threshold (K : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ {M : Labels → IndependentMarking} {P : BackgroundScale}
      {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
      {p : Labels} {s : Tip → Bool} {L H θ J B Z D W Y N : ℝ} {S : Set Labels},
      0 ≤ L → (∀ u, (M u).atlas = P) →
      (∀ u ∈ S, (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) →
      ∀ u ∈ S, ∀ v : ℕ → Labels, (∀ n, v n ∈ S) → SharedPatches (M u) (correctionOrbit T ∘ v) := by
  obtain ⟨τ,d,tp,dp,far⟩ := fixed_outer_windows
  obtain ⟨C,_,win⟩ := window_regular_prefix
  obtain ⟨δ,ep,bd⟩ := win K
  refine ⟨min d (min 1 δ),lt_min dp (lt_min one_pos ep),?_⟩
  intro R hr M P T p s L H θ J B Z D W Y N S lp atlas sol
  have atEq (u v) : (M u).atlas = (M v).atlas := (atlas _).trans (atlas _).symm
  obtain ⟨rd,ro,re⟩ := (by simpa only [lt_min_iff] using hr.2 : R < d ∧ R < 1 ∧ R < δ)
  have ap := pow_pos hr.1 8
  have ae := (pow_le_of_le_one hr.1.le ro.le (by decide : (8:ℕ) ≠ 0)).trans_lt re
  intro u hu v hv
  apply share_sites (H:=H) (D:=C*(4*(4*(L*R^60)))) hr.1 tp _ (far R ⟨hr.1,rd⟩ (M u))
  · intro n k
    obtain ⟨_,h,det,hn,sq,eq,stay,_,_,pt,_⟩ := sol _ (hv n)
    have q : 4*(K*gain (R^8))^2 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith only [sq]⟩
    have dp' : 0 ≤ 4*(L*R^60) := by positivity
    exact win_atlas_eq (atEq (v n) u) (bd _ ⟨ap,ae⟩ _ h det hn (T:=T (v n))
      (fun b => (eq b _).mp rfl) (k+1) (fun j _ => stay j) _
      (mul_nonneg (by norm_num) dp') (fun j _ => pt.orbit_gap h q dp' j))
  · intro n
    obtain ⟨_,_,_,_,_,_,_,_,cap,_⟩ := sol _ (hv n)
    exact cap_atlas_eq (atEq (v n) u) cap


theorem joint_threshold (K : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ {M : Labels → IndependentMarking} {P : BackgroundScale}
      {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
      {p : Labels} {s : Tip → Bool} {L H θ J B Z D W Y N : ℝ} {S : Set Labels},
      0 ≤ L → (∀ u, (M u).atlas = P) → EnergyLipschitz M T S →
      (∀ u ∈ S, (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) →
      CorrectionContinuous T S := by
  obtain ⟨ε,ep,get⟩ := shared_threshold K
  refine ⟨ε,ep,?_⟩
  intro R hr M P T p s L H θ J B Z D W Y N S lp atlas en sol
  have atEq (u v) : (M u).atlas = (M v).atlas := (atlas _).trans (atlas _).symm
  apply en.joint (fun u _ v _ => atEq u v)
  · intro u hu
    exact ⟨_,_,(sol u hu).2.1⟩
  · intro u hu
    obtain ⟨_,_,_,_,_,_,_,_,_,pt,_⟩ := sol u hu
    exact fun F => pt.convergence F
  · intro u hu
    obtain ⟨_,_,_,_,_,_,_,patch,_⟩ := sol u hu
    exact patch
  exact get R hr (p:=p) (s:=s) (H:=H) (θ:=θ) (J:=J) (B:=B) (Z:=Z)
    (D:=D) (W:=W) (Y:=Y) (N:=N) lp atlas sol

def ExactContinuous (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ S, b.active (M u)) →
    let V := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    ContinuousOn V (S ×ˢ modeBall) ∧
    ∀ v w : C2, ContinuousOn (fun z => tripleMetric (V z) v w) (S ×ˢ modeBall)

theorem CorrectionContinuous.exact_fields {A : Labels → Mat} {S : Set Labels}
    (cv : CorrectionContinuous T S)
    (joint : ∀ u ∈ S, JointModel M A u)
    (pt : ∀ u ∈ S, ∃ a k q d h, (M u).PointwiseSolution (A u) a k q d h (correctionOrbit T u)) :
    ExactContinuous M A T S := by
  intro b act V
  have cont : ContinuousOn V (S ×ˢ modeBall) := by
    intro z hz
    have sm := (joint _ hz.1 b.i b.o b.r b.t z.2).2
    exact sm.continuousAt.continuousWithinAt.add (cv b z hz)
  have unit (z) (hz : z ∈ S ×ˢ modeBall) : UnitWedge (V z) := by
    obtain ⟨_,_,_,_,_,sol⟩ := pt z.1 hz.1
    exact unitWedge_of_gram b.i (sol.local_gram b.i b.o b.hr b.ht (act _ hz.1 hz.2))
  refine ⟨cont,?_⟩
  intro v w
  have c : ContinuousOn (fun z => canonicalMetric (V z) v w) (S ×ˢ modeBall) :=
    fun z hz => ((unit z hz).definite.metric_smooth v w).continuousAt.comp_continuousWithinAt
      (cont z hz)
  exact c.congr (fun z hz => by dsimp only;rw [(unit z hz).canonical_eq])


theorem common_sites {S : Set Labels} (atlas : ∀ u, (M u).atlas = P)
    {u : Labels} (patches : (M u).OrbitPatches (correctionOrbit T u)) (y : Resolved) :
    ∃ b : ModeSite, y ∈ b.region ∧ ∀ v ∈ S, b.active (M v) := by
  obtain ⟨i,inst,o,r,t,_,eq,hr,ht,dom,_⟩ := patches y
  have sub : modeBall ⊆ (M u).zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  let b : ModeSite := ⟨i,inst,o,r,t,hr,ht,fun z hz => i.chart_target ▸ (sub hz).1⟩
  have e : b.point 0 = y := by change i.chart.symm (zoom o r t 0) = _; simp [zoom,eq]
  refine ⟨b,e ▸ b.mem_region (x:=0) (mem_ball_self (by norm_num)),?_⟩
  intro v _
  change modeBall ⊆ (M v).zoomDomain i o r t
  unfold zoomDomain activeChart at sub ⊢
  rwa [atlas,←atlas u]

end Ricci5.Kummer.Forms.IndependentMarking
