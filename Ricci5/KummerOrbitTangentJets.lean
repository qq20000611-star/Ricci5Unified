import Ricci5.KummerOrbitUniformCompact

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 110000
local instance instTangentJetsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E F : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def SliceJets (f : ι → C2 → E) : Prop :=
  ∀ i x, x ∈ modeBall → ∀ v : ℕ → ι, Tendsto v atTop (𝓝 i) →
    ∀ z : ℕ → C2, Tendsto z atTop (𝓝 x) → JetAlong 3 (f ∘ v) (f i) z x

variable {f : ι → C2 → E}

theorem SliceJets.continuous (h : SliceJets f) (k : ℕ) (hk : k ≤ 3) :
    ContinuousOn (fun z : ι × C2 => iteratedFDeriv ℝ k (f z.1) z.2) (univ ×ˢ modeBall) := by
  intro z hz
  apply tendsto_of_subseq_tendsto
  intro a ha
  have lim := ha.mono_right nhdsWithin_le_nhds
  exact ⟨id,(h z.1 z.2 hz.2 (Prod.fst ∘ a) (continuous_fst.continuousAt.tendsto.comp lim)
    (Prod.snd ∘ a) (continuous_snd.continuousAt.tendsto.comp lim)).jets k hk⟩

theorem SliceJets.triple {P : ι → C2 → CoupledRows} (h : SliceJets P) :
    ContinuousOn (fun z : ι × C2 => tripleJet (P z.1) z.2) (univ ×ˢ modeBall) := by
  apply ContinuousOn.prodMk
  · intro z hz
    apply tendsto_of_subseq_tendsto
    intro a ha
    have lim := ha.mono_right nhdsWithin_le_nhds
    exact ⟨id,(h z.1 z.2 hz.2 (Prod.fst ∘ a) (continuous_fst.continuousAt.tendsto.comp lim)
      (Prod.snd ∘ a) (continuous_snd.continuousAt.tendsto.comp lim)).value⟩
  · have e : (fun z : ι × C2 => fderiv ℝ (P z.1) z.2) =
        (continuousMultilinearCurryFin1 ℝ C2 CoupledRows) ∘
          (fun z : ι × C2 => iteratedFDeriv ℝ 1 (P z.1) z.2) := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      exact (iteratedFDeriv_one_apply (𝕜:=ℝ) (f:=P z.1) (x:=z.2) (fun _ => v)).symm
    rw [e]
    exact (continuousMultilinearCurryFin1 ℝ C2 CoupledRows).continuous.comp_continuousOn
      (h.continuous 1 (by decide))

theorem SliceJets.sup [CompactSpace ι] (h : SliceJets f)
    (sm : ∀ i, ContDiffOn ℝ ∞ (f i) modeBall) : UniformJetSup f 3 :=
  uniform_of_continuous_jets sm h.continuous

omit [FirstCountableTopology ι] in
theorem SliceJets.param {d : ℝ} {B : Labels → C2 → E} {u : ι → Labels}
    (cu : Continuous u) (sub : ∀ i, u i ∈ closedBall (0:Labels) d)
    (sm : ∀ i, ContDiffOn ℝ ∞ (B (u i)) modeBall)
    (ct : ∀ k ≤ 3, ContinuousOn (fun z : Labels × C2 => iteratedFDeriv ℝ k (B z.1) z.2)
      (closedBall (0:Labels) d ×ˢ modeBall)) :
    SliceJets (fun i => B (u i)) := by
  intro i x hx v hv z hz
  have h (i : ι) (x) (h : x ∈ modeBall) : ContDiffAt ℝ (↑(3:ℕ)) (B (u i)) x :=
    ((sm i).contDiffAt (isOpen_ball.mem_nhds h)).of_le (by simp)
  refine ⟨h i x hx,?_,?_⟩
  · filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx)] with n hn using h (v n) _ hn
  intro k hk
  have t : Tendsto (fun n => u (v n)) atTop (𝓝 (u i)) := cu.continuousAt.tendsto.comp hv
  have lim : Tendsto (fun n => (u (v n),z n)) atTop
      (𝓝[closedBall (0:Labels) d ×ˢ modeBall] (u i,x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨t.prodMk_nhds hz,?_⟩
    filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx)] with n hn
    exact ⟨sub _,hn⟩
  exact (ct k hk (u i,x) ⟨sub i,hx⟩).tendsto.comp lim

def tangentRhs (q : (ChartTriple × ChartTriple) × ChartTriple) : Fin 3 → Period :=
  fun j => -(crossRow j q.1.2 q.2 + (2:ℝ)⁻¹ •
    (crossRow j q.2 q.1.1 + crossRow j q.1.1 q.2))

theorem tangentRhs_smooth : ContDiff ℝ ∞ tangentRhs := by
  apply contDiff_pi.mpr
  intro j
  have w : ContDiff ℝ ∞ (fun q : (ChartTriple × ChartTriple) × ChartTriple => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have a : ContDiff ℝ ∞ (fun q : (ChartTriple × ChartTriple) × ChartTriple => q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have v : ContDiff ℝ ∞ (fun q : (ChartTriple × ChartTriple) × ChartTriple => q.2) := contDiff_snd
  exact ((((crossRow j).contDiff.comp a).clm_apply v).add
      (((((crossRow j).contDiff.comp v).clm_apply w).add
        (((crossRow j).contDiff.comp w).clm_apply v)).const_smul (2:ℝ)⁻¹)).neg

theorem tangentRhs_eq {W X V Y : ChartTriple} (h : ∀ j, balanceVariation j W X V Y = 0) :
    coupledSymbol W X Y = tangentRhs ((W,X),V) := by
  funext j
  unfold tangentRhs
  apply eq_neg_of_add_eq_zero_left
  rw [coupledSymbol_apply,←h j]
  simp only [balanceVariation,map_zero,_root_.zero_apply,add_zero,zero_add,smul_add]
  abel

omit [FirstCountableTopology ι] in
theorem SliceJets.coupled {W X V Y : ι → C2 → ChartTriple}
    (w : SliceJets W) (a : SliceJets X) (v : SliceJets V)
    (eq : ∀ i x, x ∈ modeBall → ∀ j, balanceVariation j (W i x) (X i x) (V i x) (Y i x) = 0) :
    SliceJets (fun i x => coupledSymbol (W i x) (X i x)) ∧
    SliceJets (fun i x => coupledSymbol (W i x) (X i x) (Y i x)) := by
  constructor
  · intro i x hx b hb z hz
    exact ((w i x hx b hb z hz).prod (a i x hx b hb z hz)).post (q:=fun p : ChartTriple × ChartTriple => coupledSymbol p.1 p.2) coupledSymbol_smooth.contDiffAt
  · intro i x hx b hb z hz
    have k := (((w i x hx b hb z hz).prod (a i x hx b hb z hz)).prod
      (v i x hx b hb z hz)).post tangentRhs_smooth.contDiffAt
    apply k.congr
    · filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx)] with n hn
      filter_upwards [isOpen_ball.mem_nhds hn] with y hy using tangentRhs_eq (eq (b n) y hy)
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy using tangentRhs_eq (eq i y hy)

end Ricci5.Kummer.Forms.IndependentMarking
