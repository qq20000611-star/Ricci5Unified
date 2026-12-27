import Ricci5.KummerClassicalAssembly
import Ricci5.KummerDiagonalRows
import Ricci5.KummerUnitLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In a single rescaled chart we take the approximation limit before
performing the uniform estimate. No growth rate of the intermediate
norms is used in the estimate. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric
open Schauder.SecondOrder.Frame

variable {P : ℕ → BackgroundScale} {u f : ℕ → OneForm} {ν α : ℝ}
    {p : R} {m : ℕ → SecondOrder.MetricField} {G : SecondOrder.MetricField}

theorem UnitLimit.interior (ha : 0 < α) (hb : α < 1)
    (h : ∀ n, UnitLimit (P n) ν α (u n) (f n)) (a : ℕ → SchauderPatch)
    (pos : (G p).PosDef) (jets : MetricTwoJetLimit atTop (fun _ : ℕ => p) p m G)
    (metric : ∃ s L : ℝ, 0 < s ∧ ∀ᶠ n in atTop,
      (∀ x ∈ closedBall p s, RegularAt (m n) x) ∧
      ConnectionBounds (m n) 1 (closedBall p s) s α L)
    (sm : SmoothMetricAt p m) (src : SourceAt p α (fun n => (a n).read (P n) (ν+2) (f n)))
    (values : ∀ (w z : ℕ → OneForm), (∀ n, Equations (geometry (P n)) (w n) (z n)) →
      (∀ n, atWeight (geometry (P n)) ν (w n) 1) →
      ValueAt p m (fun n => (a n).read (P n) ν (w n)))
    (eq : ∀ (w z : ℕ → OneForm), (∀ n, Equations (geometry (P n)) (w n) (z n)) →
      EquationAt p m (fun n => (a n).read (P n) ν (w n)) (fun n => (a n).read (P n) (ν+2) (z n)))
    (est : ∀ (w z : ℕ → OneForm), (∀ n, Normalized (P n) ν α (w n) (z n)) →
      InteriorAt p α (fun n => (a n).read (P n) ν (w n))) :
    InteriorAt p α (fun n => (a n).read (P n) ν (u n)) := by
  have conv : Tendsto (fun n => m n p) atTop (𝓝 (G p)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (jets.entries i j).value
  apply assemble_classical ha hb pos conv metric sm src
  choose D w z dp we wb wn wl zl using fun n => (h n).approx
  obtain ⟨s,L,hs,met⟩ := metric
  refine OnBall.diagonal_rows (g:=m) (w:=fun n j => (a n).read (P n) ν (w n j))
    (z:=fun n j => (a n).read (P n) (ν+2) (z n j)) ha D dp
    ⟨s,hs,met.mono fun _ h => h.1⟩ ?_
    (fun n => (a n).read_tendsto _ _ (wl n)) (fun n => (a n).read_tendsto _ _ (zl n))
  intro j
  refine ⟨values _ _ (fun n => we n (j n)) (fun n => wb n (j n)),
    eq _ _ (fun n => we n (j n)),?_⟩
  have t := est _ _ (fun n => wn n (j n))
  simp only [SchauderPatch.read_smul] at t
  exact t

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
