import Ricci5.KummerOrbitParameterJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


def pullTriple (p : (C2 →L[ℝ] C2) × ChartTriple) : ChartTriple :=
  fun j => (p.2 j).compContinuousLinearMap p.1

theorem pullTriple_smooth (p : (C2 →L[ℝ] C2) × ChartTriple) :
    ContDiffAt ℝ ∞ pullTriple p := by
  apply contDiffAt_pi.mpr
  intro j
  apply two_of_pairs
  intro v w
  have h : ContDiffAt ℝ ∞ (fun q : (C2 →L[ℝ] C2) × ChartTriple =>
      insertion (q.1 v) (q.2 j) (q.1 w)) p := by fun_prop
  apply h.congr_of_eventuallyEq
  filter_upwards with q
  change q.2 j (q.1 ∘ ![v,w]) = insertDir _ _ _
  rw [insertDir_apply,show q.1 ∘ ![v,w] = ![q.1 v,q.1 w] by funext i; fin_cases i <;> rfl]

variable {s t : ModeSite} {x : C2}

theorem ModeSite.change_smooth (hx : x ∈ modeBall) (ht : s.point x ∈ t.region) :
    ContDiffAt ℝ ∞ (t.coord ∘ s.point) x ∧
    ContDiffAt ℝ ∞ (s.matrix t ∘ s.point) x := by
  have h : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (t.i.chart ∘ s.i.chart.symm)
      (s.i.chart (s.point x)) :=
    (chart_change_hol (s.frame (s.mem_region hx)) (t.frame ht)).restrict_scalars ℝ
  rw [show s.i.chart (s.point x) = zoom s.o s.r s.t x from
    s.i.chart.right_inv (s.target hx)] at h
  have z := (zoom_smooth s.o s.r s.t).contDiffAt (x:=x)
  have b : ContDiff ℝ ∞ t.back := by unfold back; fun_prop
  constructor
  · exact b.contDiffAt.comp x ((h.of_le le_top).comp x z)
  · have d := (h.fderiv_right (m:=∞) (by simp)).comp x z
    have a := (contDiffAt_const (c:=t.stretch.symm.toContinuousLinearMap)).clm_comp
      (d.clm_comp (contDiffAt_const (c:=s.stretch.toContinuousLinearMap)))
    apply a.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp only [Function.comp_apply,matrix,show s.i.chart (s.point y) = zoom s.o s.r s.t y from
      s.i.chart.right_inv (s.target hy)]


theorem JetAlong.post {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℕ → E → F} {g : E → F} {z : ℕ → E} {x : E} {q : F → G}
    (a : JetAlong 3 f g z x) (b : ContDiffAt ℝ ∞ q (g x)) :
    JetAlong 3 (fun n => q ∘ f n) (q ∘ g) z x :=
  JetAlong.comp (f:=f) (g:=g) (JetAlong.fixed (b.of_le (by simp)) a.value) a

theorem ModeSite.jet_transport (M : IndependentMarking) {a : OrbitSeq} {w : ℕ → OrbitSeq}
    (cv : AllFrames a) (cw : ∀ n, AllFrames (w n))
    (hx : x ∈ modeBall) (ht : s.point x ∈ t.region) {z : ℕ → C2} (hz : Tendsto z atTop (𝓝 x))
    (lim : JetAlong 3 (t.correction ∘ w) (t.correction a)
      ((t.coord ∘ s.point) ∘ z) (t.coord (s.point x))) :
    JetAlong 3 (s.correction ∘ w) (s.correction a) z x := by
  obtain ⟨b,d⟩ := change_smooth hx ht
  have h := (JetAlong.fixed (d.of_le (m:=(↑(3:ℕ))) (by simp)) hz).prod
    ((show JetAlong 3 (t.correction ∘ w) (t.correction a) (fun n => (t.coord ∘ s.point) (z n)) ((t.coord ∘ s.point) x) from lim).comp (JetAlong.fixed (b.of_le (by simp)) hz))
  have g := h.post (pullTriple_smooth _)
  have near : ∀ᶠ y in 𝓝 x, y ∈ modeBall ∧ s.point y ∈ t.region :=
    inter_mem (isOpen_ball.mem_nhds hx) ((s.point_continuous.continuousAt
      (isOpen_ball.mem_nhds hx)).eventually (t.open_region.mem_nhds ht))
  have e {y : C2} (hy : y ∈ modeBall) (ty : s.point y ∈ t.region)
      {u : OrbitSeq} (cu : AllFrames u) :
      s.correction u y = pullTriple (s.matrix t (s.point y),t.correction u (t.coord (s.point y))) := by
    funext j
    have eq := correction_change M cu (s.mem_region hy) ty j
    rwa [s.coord_point hy] at eq
  apply g.congr
  · filter_upwards [hz.eventually near.eventually_nhds] with n hn
    filter_upwards [hn] with y hy using e hy.1 hy.2 (cw n)
  · filter_upwards [near] with y hy using e hy.1 hy.2 cv

variable {M : Labels → IndependentMarking}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}

def MovingJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set Labels) (f : Labels → C2 → E) : Prop :=
  ∀ u ∈ S, ∀ x ∈ modeBall, ∀ v : ℕ → Labels, (∀ n, v n ∈ S) →
    Tendsto v atTop (𝓝 u) → ∀ z : ℕ → C2, Tendsto z atTop (𝓝 x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ JetAlong 3 (f ∘ v ∘ φ) (f u) (z ∘ φ) x

theorem MovingJets.continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Labels → C2 → E} (h : MovingJets S f) (i : ℕ) (hi : i ≤ 3) :
    ContinuousOn (fun z : Labels × C2 => iteratedFDeriv ℝ i (f z.1) z.2) (S ×ˢ modeBall) := by
  intro z hz
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨ψ,mp,good⟩ := Tendsto.subseq_mem (V:=fun _ => S ×ˢ modeBall)
    (fun _ => self_mem_nhdsWithin) ha
  have lim := (ha.mono_right nhdsWithin_le_nhds).comp mp.tendsto_atTop
  obtain ⟨φ,mf,j⟩ := h _ hz.1 _ hz.2 (Prod.fst ∘ a ∘ ψ) (fun n => (good n).1)
    (continuous_fst.continuousAt.tendsto.comp lim) (Prod.snd ∘ a ∘ ψ) (continuous_snd.continuousAt.tendsto.comp lim)
  exact ⟨ψ ∘ φ,j.jets i hi⟩

theorem CorrectionContinuous.moving_jets (cv : CorrectionContinuous T S)
    (all : ∀ u ∈ S, AllFrames (correctionOrbit T u))
    (shared : ∀ u ∈ S, ∀ v : ℕ → Labels, (∀ n, v n ∈ S) →
      SharedPatches (M u) (correctionOrbit T ∘ v)) (s : ModeSite) :
    MovingJets S (s.correction ∘ correctionOrbit T) := by
  intro u hu x hx v hv lv z hz
  obtain ⟨φ,t,D,mono,ht,dom,reg⟩ := shared u hu v hv (s.point x)
  obtain ⟨C,_,bd⟩ := quantitative_patch
  let w := correctionOrbit T ∘ v ∘ φ
  have cw (n) : AllFrames (w n) := all _ (hv (φ n))
  have sp (n) : SpatialBound (t.correction (w n)) (Real.sqrt (C*D)) :=
    bd (M u) t.i t.o _ _ D dom _ (cw n) (reg n)
  refine ⟨φ,mono,ModeSite.jet_transport (w:=w) (z:=z ∘ φ) (s:=s) (t:=t) (M u) (all u hu) cw hx ht (hz.comp mono.tendsto_atTop) ?_⟩
  refine spatial_jet_limit (F:=ChartTriple) (r:=(t.coord ∘ s.point) ∘ z ∘ φ) (v:=t.correction ∘ w) (w:=t.correction (correctionOrbit T u)) (Real.sqrt_nonneg _) sp ?_ ht.2
    ((ModeSite.change_smooth hx ht).1.continuousAt.tendsto.comp (hz.comp mono.tendsto_atTop))
  intro y hy
  have q : Tendsto (fun n => (v (φ n),y)) atTop (𝓝[S ×ˢ modeBall] (u,y)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(lv.comp mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun n => ⟨hv (φ n),hy⟩⟩
  have l := (cv t (u,y) ⟨hu,hy⟩).tendsto.comp q
  dsimp only [Function.comp_def,w] at l ⊢
  exact l

end Ricci5.Kummer.Forms.IndependentMarking
