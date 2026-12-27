import Ricci5.KummerCapRoughPeak
import Ricci5.KummerTailJets
import Ricci5.MetricJetSubsequence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Two-chart compactness in the cap branch of the Bianchi estimate.
The limiting one-form and the common subsequence are constructed here. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {δ M r : ℝ}
  {A : ℕ → Bool → R → Mat}


structure CapRoughData (P : ℕ → BackgroundScale) (δ : ℝ) (u : ℕ → OneForm)
    (b : ℕ → Tip) (r : ℝ) (A : ℕ → Bool → R → Mat) : Prop where
  bounds : ∀ i, TailC2Bounds (fun n => realCap (P n) δ (u n) (b n) i)
  metric : ∀ i (x : ℕ → R) p, Tendsto x atTop (𝓝 p) →
    MetricTwoJetLimit atTop x p (fun n => A n i) (scaledCap r)
  residual : ∀ i x, Tendsto (fun n =>
    Dilation.dualLength (A n i x)
      (roughOne (A n i) (realCap (P n) δ (u n) (b n) i) x)) atTop (𝓝 0)

namespace CapRoughData

theorem subseq (h : CapRoughData P δ u b r A) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    CapRoughData (P ∘ φ) δ (u ∘ φ) (b ∘ φ) r (A ∘ φ) :=
  ⟨fun i => (h.bounds i).subseq hm,fun i _ p hx =>
    MetricTwoJetLimit.moving_subseq (fun y => h.metric i y p) hm hx,
    fun i x => (h.residual i x).comp hm.tendsto_atTop⟩

theorem extract (h : CapRoughData P δ u b r A) :
    ∃ (φ : ℕ → ℕ) (v : Bool → R → R), StrictMono φ ∧
      CapRoughConvergence (P ∘ φ) δ (u ∘ φ) (b ∘ φ) r (A ∘ φ) v ∧
      ∀ i, TailC2Limit (fun n => realCap (P (φ n)) δ (u (φ n)) (b (φ n)) i) (v i) := by
  obtain ⟨ψ,v₀,hψ,H₀⟩ := (h.bounds false).extract
  obtain ⟨ξ,v₁,hξ,H₁⟩ := ((h.subseq hψ).bounds true).extract
  let v : Bool → R → R := fun i => if i then v₁ else v₀
  let φ := ψ ∘ ξ
  have hm : StrictMono φ := hψ.comp hξ
  have conv (i) : TailC2Limit (fun n => realCap (P (φ n)) δ (u (φ n)) (b (φ n)) i) (v i) := by
    cases i
    · exact H₀.subseq hξ
    · exact H₁
  have H := h.subseq hm
  refine ⟨φ,v,hm,⟨?_,H.metric,fun i _ _ hx => (conv i).covector (H.bounds i) hx,H.residual⟩,conv⟩
  intro i j
  let L : R →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact L.contDiff.comp (conv i).reg

end CapRoughData

end Ricci5.Kummer.Concentration
