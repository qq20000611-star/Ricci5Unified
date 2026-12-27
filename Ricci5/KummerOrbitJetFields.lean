import Ricci5.KummerOrbitJetTransport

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


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {v : ℕ → E} {u : E} {z : ℕ → F} {x : F}

theorem JetAlong.slice {f : E × F → G} (h : ContDiffAt ℝ ∞ f (u,x))
    (hv : Tendsto v atTop (𝓝 u)) (hz : Tendsto z atTop (𝓝 x)) :
    JetAlong 3 (fun n y => f (v n,y)) (fun y => f (u,y)) z x := by
  have c : JetAlong 3 (fun n (_ : F) => v n) (fun _ => u) z x := by
    refine ⟨contDiffAt_const,Eventually.of_forall fun _ => contDiffAt_const,?_⟩
    intro i _
    cases i with
    | zero => exact ((continuousMultilinearCurryFin0 ℝ F E).symm.continuous.tendsto _).comp hv
    | succ i => simp only [iteratedFDeriv_succ_const]; exact tendsto_const_nhds
  exact (c.prod (JetAlong.fixed contDiffAt_id hz)).post h

variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}

theorem MovingJets.metric {V : Labels → C2 → ChartTriple} (a : MovingJets S V)
    (unit : ∀ u ∈ S, ∀ y ∈ modeBall, UnitWedge (V u y)) (p q : C2) :
    MovingJets S (fun u y => tripleMetric (V u y) p q) := by
  intro b hb y hy w hw h z hz
  obtain ⟨φ,m,j⟩ := a b hb y hy w hw h z hz
  refine ⟨φ,m,?_⟩
  have k := j.post ((unit b hb y hy).definite.metric_smooth p q)
  apply k.congr
  · filter_upwards [(hz.comp m.tendsto_atTop).eventually (isOpen_ball.mem_nhds hy)] with n hn
    filter_upwards [isOpen_ball.mem_nhds hn] with t ht
    dsimp only [Function.comp_apply]
    rw [(unit _ (hw (φ n)) _ ht).canonical_eq]
  · filter_upwards [isOpen_ball.mem_nhds hy] with t ht
    dsimp only [Function.comp_apply]
    rw [(unit _ hb _ ht).canonical_eq]

def ExactJets (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ S, b.active (M u)) →
    let V := fun u => b.triple (M u) (A u) (correctionOrbit T u)
    ∀ i : ℕ, i ≤ 3 →
      ContinuousOn (fun z : Labels × C2 => iteratedFDeriv ℝ i (V z.1) z.2) (S ×ˢ modeBall) ∧
      ∀ p q : C2, ContinuousOn (fun z : Labels × C2 =>
        iteratedFDeriv ℝ i (fun y => tripleMetric (V z.1 y) p q) z.2) (S ×ˢ modeBall)

theorem exact_jets (cv : ∀ b : ModeSite, MovingJets S (b.correction ∘ correctionOrbit T))
    (joint : ∀ u ∈ S, JointModel M A u)
    (pt : ∀ u ∈ S, ∃ a k q d h, (M u).PointwiseSolution (A u) a k q d h (correctionOrbit T u)) :
    ExactJets M A T S := by
  intro b act V i hi
  have a : MovingJets S V := by
    intro u hu x hx v hv h z hz
    obtain ⟨φ,m,j⟩ := cv b u hu x hx v hv h z hz
    have l := JetAlong.slice (joint _ hu b.i b.o b.r b.t x).2
      (h.comp m.tendsto_atTop) (hz.comp m.tendsto_atTop)
    have sm : ContDiff ℝ ∞ (fun p : ChartTriple × ChartTriple => p.1 + p.2) :=
      contDiff_fst.add contDiff_snd
    exact ⟨φ,m,(l.prod j).post sm.contDiffAt⟩
  refine ⟨a.continuous i hi,fun p q => (a.metric ?_ p q).continuous i hi⟩
  intro u hu y hy
  obtain ⟨_,_,_,_,_,sol⟩ := pt u hu
  exact unitWedge_of_gram b.i (sol.local_gram b.i b.o b.hr b.ht (act _ hu hy))

end Ricci5.Kummer.Forms.IndependentMarking
