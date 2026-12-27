import Ricci5.KummerCapWeightedExclusion
import Ricci5.KummerConcentrationGeometry

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The weighted supremum contradiction on the compact resolution.
After using the two-chart estimate at every exceptional curve, a
nonvanishing sequence has a flat exterior or intermediate cone subsequence. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup

open Function Metric
variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {ν M c : ℝ}
  {r : Tip → ℝ} {g : ℕ → Tip → Bool → R → Mat} {e : ℕ → ℝ}

/-- If a point has a cap representation, the lower bound must hold
in that chart, including either representation of a point in the overlap. -/
def Peak (P : BackgroundScale) (ν : ℝ) (u : OneForm)
    (g : Tip → Bool → R → Mat) (y : Resolved) (c : ℝ) : Prop :=
  ∀ b i (f : affineDomain), chartParam b i f = y → c ≤ weighted P ν u b i (g b i) f

theorem alternatives (hν : 0<ν) (hr : ∀ b, 0<r b)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (small : ∀ b, SmallCorrection P (r b) (fun n => g n b))
    (reg : ∀ b i, TailC2Bounds (fun n => realCap (P n) (-ν) (u n) b i))
    (hb : ∀ b, ∀ᶠ n in atTop, PointBound (P n) ν (u n) b (g n b) M)
    (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ b, ∀ᶠ n in atTop, ForcingBound (P n) ν (u n) b (g n b) (e n))
    {y : ℕ → Resolved} (hc : 0<c)
    (peak : ∀ᶠ n in atTop, Peak (P n) ν (u n) (g n) (y n) c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (FlatMarks (P ∘ φ) (y ∘ φ) ∨ ConeMarks (P ∘ φ) (y ∘ φ)) := by
  obtain ⟨φ,hm,H⟩ := classify_sites y hS sep
  refine ⟨φ,hm,?_⟩
  rcases H with exterior | cap | cone
  · exact Or.inl exterior
  · obtain ⟨b,i,z,p,hz,sites⟩ := cap
    have decay := weighted_uniform (u:=u) (b:=fun _ => b) (m:=fun n => g n b)
      hν (hr b) ha sep (small b) (reg b) (hb b) he (hf b) (isCompact_closedBall p 1) hc
    obtain ⟨n,hN,hs,hp⟩ := ((hm.tendsto_atTop.eventually decay).and
      ((hz.eventually (closedBall_mem_nhds p one_pos)).and (hm.tendsto_atTop.eventually peak))).exists
    obtain ⟨f,hy,eqn,_⟩ := sites n
    exact False.elim ((hp b i f hy).not_gt (hN i (z n) hs f eqn))
  · exact Or.inr cone

end CapBlowup

end Ricci5.Kummer.Concentration
