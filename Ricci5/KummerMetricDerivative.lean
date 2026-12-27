import Ricci5.KummerSlopeOperator
import Ricci5.KummerSlopeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On each strictly smaller ball, convergence of the coefficient
difference quotients in Hölder norm implies operator-norm differentiability.
Only the fixed comparison constant at this background is used. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

def HasJetVariation (p : Resolved → SchauderPatch) (α δ : ℝ)
    (m : ℝ → ChartMetrics) (d : JetRows) (t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < δ → ∃ q : ℝ → ℝ, Tendsto q (𝓝[≠] t) (𝓝 0) ∧
    ∀ᶠ a in 𝓝[≠] t, JetSlopeBound p α s (q a) (m a) (m t) (a-t)⁻¹ d

def RepresentsVariation (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α δ : ℝ) (d : JetRows) (D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α) : Prop :=
  ∀ u y, ∀ x ∈ ball (p y).center δ,
    (p y).read P (ν+2) (TestSource.toForm (D u)) x = jetAction P p ν d (WeightedC2.toForm u) y x

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ t : ℝ}
    {A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    {d : JetRows} {m : ℝ → ChartMetrics}

theorem HasJetVariation.derivative (h : HasJetVariation p α δ m d t)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (rep : ∀ᶠ a in 𝓝 t, RepresentsDrift P p ν α δ (m a) (A a)) :
    ∃ D, HasDerivAt A D t ∧ RepresentsVariation P p ν α δ d D := by
  have local_expansion (s : ℝ) (hs : 0 < s) (lt : s < δ) :
      ∃ q : ℝ → ℝ, Tendsto q (𝓝[≠] t) (𝓝 0) ∧
        ∀ᶠ a in 𝓝[≠] t, 0 ≤ q a ∧ SlopeBound P p ν α δ s (q a) (slope A t a) d := by
    obtain ⟨q,lim,b⟩ := h s hs lt
    refine ⟨q,lim,?_⟩
    filter_upwards [b,rep.filter_mono nhdsWithin_le_nhds] with a err ra
    exact ⟨err.nonneg,err.apply_slope ha hb hs lt (lt.le.trans le) ra rep.self_of_nhds⟩
  obtain ⟨C,hC,cmp⟩ := PatchBound.comparison valid hd (half_pos hd) lo ha hb
  obtain ⟨q,lim,exp⟩ := local_expansion _ (half_pos hd) (half_lt_self hd)
  obtain ⟨D,der⟩ := SlopeBound.derivative (half_pos hd).le hC.le cmp lim exp
  refine ⟨D,der,?_⟩
  intro u y x hx
  obtain ⟨s,inside,lt⟩ := exists_between (mem_ball.mp hx)
  obtain ⟨r,hr,b⟩ := local_expansion s (dist_nonneg.trans_lt inside) lt
  exact SlopeBound.limit der hr (b.mono fun _ e => e.2) u y x (mem_closedBall.mpr inside.le)

end Ricci5.Kummer.RealGeometry
