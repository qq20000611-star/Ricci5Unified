import Ricci5.KummerCapRoughLimit
import Ricci5.FibreRoughLimitZero

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The cap branch of the weighted-supremum contradiction. Both the
residual and the value at the moving marked point are measured using the
varying metric. The fields on the two charts come from the same global
one-form on the Kummer surface. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {δ M r : ℝ}
  {v : Bool → R → R} {A : ℕ → Bool → R → Mat}

def scaledCap (r : ℝ) (x : R) := r • gram 1 x

theorem scaledCap_pos (hr : 0<r) (x : R) : (scaledCap r x).PosDef :=
  (gram_positive one_pos x).smul hr

/-- The jet hypotheses here retain the compactness step of the argument. -/
structure CapRoughConvergence (P : ℕ → BackgroundScale) (δ : ℝ) (u : ℕ → OneForm)
    (b : ℕ → Tip) (r : ℝ) (A : ℕ → Bool → R → Mat) (v : Bool → R → R) : Prop where
  smooth : ∀ i j, ContDiff ℝ 2 (fun x => v i x j)
  metric : ∀ i (x : ℕ → R) p, Tendsto x atTop (𝓝 p) →
    MetricTwoJetLimit atTop x p (fun n => A n i) (scaledCap r)
  covector : ∀ i (x : ℕ → R) p, Tendsto x atTop (𝓝 p) →
    OneFormJetLimit atTop x p (fun n => realCap (P n) δ (u n) (b n) i) (v i)
  residual : ∀ i x, Tendsto (fun n =>
    Dilation.dualLength (A n i x)
      (roughOne (A n i) (realCap (P n) δ (u n) (b n) i) x)) atTop (𝓝 0)

theorem CapRoughConvergence.zero (h : CapRoughConvergence P δ u b r A v)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hδ : δ<0) (hb : ∀ n, Bounded (P n) δ M (u n)) (hr : 0<r) :
    ∀ i x, v i x=0 := by
  refine cap_rough_zero (b:=b) ha hS hδ hb ?_ hr h.smooth ?_
  · intro i x
    exact tendsto_pi_nhds.mpr fun j =>
      ((h.covector i (fun _ => x) x tendsto_const_nhds).entries j).value
  · intro i x
    exact (h.covector i (fun _ => x) x tendsto_const_nhds).harmonic
      (h.metric i (fun _ => x) x tendsto_const_nhds) (scaledCap_pos hr x) (h.residual i x)

theorem CapRoughConvergence.marked_value (h : CapRoughConvergence P δ u b r A v)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hδ : δ<0) (hb : ∀ n, Bounded (P n) δ M (u n)) (hr : 0<r)
    (i : Bool) {x : ℕ → R} {p : R} (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun n => Dilation.dualLength (A n i (x n))
      (realCap (P n) δ (u n) (b n) i (x n))) atTop (𝓝 0) := by
  have t := (h.covector i x p hx).length (h.metric i x p hx) (scaledCap_pos hr p).det_pos.ne'
  rw [h.zero ha hS hδ hb hr i p] at t
  simpa [Dilation.dualLength] using! t

end Ricci5.Kummer.Concentration
