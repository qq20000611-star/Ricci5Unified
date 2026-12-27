import Ricci5.KummerOrbitDerivativeLimit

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

theorem JetLip.converges {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Set C2} {L : ℝ} {f : ℕ → C2 → E} {g : C2 → E}
    {k : ℕ} (lip : JetLip U f L k) (lp : 0 ≤ L)
    (hu : IsOpen U) (sm : ∀ n, ∀ x ∈ U, ContDiffAt ℝ ∞ (f n) x)
    (cv : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (l : List C2) (hs : Short l) (hl : l.length ≤ k) :
    TendstoLocallyUniformlyOn (fun n => jetList l (f n)) (jetList l g) atTop U := by
  induction l using List.reverseRecOn with
  | nil => exact lip_local_limit hu lp (fun n => lip n [] hs hl) cv
  | append_singleton l v ih =>
    have sh : Short l := fun z hz => hs z (List.mem_append_left _ hz)
    have len : l.length < k := by simp at hl; omega
    have uni := ih sh len.le
    obtain ⟨_,der⟩ := lip_derivative_limit hu lp
      (fun n x hx => (jet_smooth l (sm n x hx)).differentiableAt (by simp))
      (lip.next lp sh len) uni
    apply lip_local_limit hu lp (fun n => lip n _ hs hl)
    intro x hx
    simp only [jet_append,jetList,along]
    exact ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp (der x hx)

def patchLimit (i : ChartIndex) (o : C2) (r t : ℝ) (u : ℕ → SmoothPotentialTriple) (x : C2) :
    ChartTriple := limUnder atTop (fun n => chartTriple i o r t (u n) x)

theorem patchLimit_frame {u : ℕ → SmoothPotentialTriple}
    (cv : ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F)
    (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2) (hx : zoom o r t x ∈ i.domain) :
    let F := i.atParam ⟨zoom o r t x,hx⟩
    Tendsto (fun n => chartTriple i o r t (u n) x) atTop (𝓝 (patchLimit i o r t u x)) ∧
    ∀ j, patchLimit i o r t u x j = liftTwo r t (orbitLimit u F j) := by
  intro F
  have lim : Tendsto (fun n => chartTriple i o r t (u n) x) atTop
      (𝓝 fun j => liftTwo r t (orbitLimit u F j)) :=
    tendsto_pi_nhds.mpr fun j =>
      ((liftTwo r t).continuous.tendsto _).comp (tendsto_pi_nhds.mp (cv F).limit j)
  unfold patchLimit
  rw [lim.limUnder_eq]
  exact ⟨lim,fun _ => rfl⟩

def ClassicalPatch (i : ChartIndex) (o : C2) (r t D : ℝ) (u : ℕ → SmoothPotentialTriple) : Prop :=
  let B := patchLimit i o r t u
  let U := ball (0:C2) (1/2)
  ContDiffOn ℝ 3 B U ∧ (∀ x ∈ U, ∀ j, extDeriv (rowField B j) x = 0) ∧
  ∀ l : List C2, Short l → l.length ≤ 3 →
    TendstoLocallyUniformlyOn (fun n => jetList l (chartTriple i o r t (u (n+1))))
      (jetList l B) atTop U ∧ ‖jetList l B 0‖^2 ≤ D

theorem classical_patch {M : IndependentMarking} {u : ℕ → SmoothPotentialTriple}
    (cv : ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t D : ℝ}
    (dom : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t)
    (reg : ∀ n, SmoothWindow (chartTriple i o r t (u (n+1))) D) :
    ClassicalPatch i o r t D u := by
  let f := fun n => chartTriple i o r t (u (n+1))
  let B := patchLimit i o r t u
  let U := ball (0:C2) (1/2)
  have hu : IsOpen U := isOpen_ball
  have dx (x) (hx : x ∈ U) : zoom o r t x ∈ i.domain :=
    i.chart_target ▸ (dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)
      (ball_subset_closedBall hx))).1
  have sm (n) (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ (f n) x :=
    chartTriple_smooth _ (dx x hx)
  have lim (x) (hx : x ∈ U) : Tendsto (fun n => f n x) atTop (𝓝 (B x)) :=
    (patchLimit_frame cv i o r t x (dx x hx)).1.comp (tendsto_add_atTop_nat 1)
  obtain ⟨L,lp,bd⟩ := patch_lipschitz M i o r t D dom
  have lip : JetLip U f L 3 := fun n l hs hl x hx y hy =>
    bd _ (reg n) l hs hl x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  have smooth : ContDiffOn ℝ 3 B U := by
    simpa only [Nat.cast_ofNat,jetList] using
      lip.regular (g:=B) lp hu sm 3 [] (by simp [Short]) (by simp) lim
  refine ⟨smooth,?_,?_⟩
  · intro x hx j
    have uni := lip.converges lp hu sm lim [] (by simp [Short]) (by simp)
    have d := (lip_derivative_limit hu lp
      (fun n z hz => (sm n z hz).differentiableAt (by simp))
      (lip.next lp (l:=[]) (by simp [Short]) (by simp)) uni).2 x hx
    let P : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj j
    let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=2) ℝ C2 ℝ
    let Q := A.comp ((ContinuousLinearMap.compL ℝ C2 ChartTriple Two) P)
    have eq (Z : C2 → ChartTriple) (dz : DifferentiableAt ℝ Z x) :
        extDeriv (rowField Z j) x = Q (fderiv ℝ Z x) := by
      change A (fderiv ℝ (P ∘ Z) x) = _
      rw [fderiv_comp x (P.differentiable _) dz,P.fderiv]
      rfl
    rw [eq B ((smooth.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp))]
    apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp d)
    apply tendsto_const_nhds.congr
    intro n
    change 0 = Q (fderiv ℝ (f n) x)
    rw [←eq _ ((sm n x hx).differentiableAt (by simp))]
    exact (scaledExact_regular ((u (n+1)).property j) (dx x hx)).2.symm
  intro l hs hl
  have conv := lip.converges lp hu sm lim l hs hl
  refine ⟨conv,?_⟩
  have zero : (0:C2) ∈ U := mem_ball_self (by norm_num)
  exact le_of_tendsto ((conv.tendsto_at zero).norm.pow 2)
    (Eventually.of_forall fun n => (reg n).2 l hs (by omega))

end Ricci5.Kummer.Forms.IndependentMarking
