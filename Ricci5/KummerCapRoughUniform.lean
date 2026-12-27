import Ricci5.KummerCapRoughExtraction

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! No compact subset of either cap chart can contain normalised peaks.
The conclusion holds for the whole sequence, including the first and
second coordinate derivatives. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {δ M r : ℝ}
  {A : ℕ → Bool → R → Mat}

namespace CapRoughData

def size (m : R → Mat) (w : R → R) (x : R) : ℝ :=
  Dilation.dualLength (m x) (w x) + ‖w x‖ + ‖fderiv ℝ w x‖ +
    ‖fderiv ℝ (fderiv ℝ w) x‖

theorem length_le (m : R → Mat) (w : R → R) (x : R) :
    Dilation.dualLength (m x) (w x) ≤ size m w x :=
  ((le_add_of_nonneg_right (norm_nonneg (w x))).trans
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ w x)))).trans (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ w) x)))

theorem value_le (m : R → Mat) (w : R → R) (x : R) : ‖w x‖ ≤ size m w x := by
  have h : 0 ≤ Dilation.dualLength (m x) (w x) := Real.sqrt_nonneg _
  exact ((le_add_of_nonneg_left h).trans (le_add_of_nonneg_right
    (norm_nonneg (fderiv ℝ w x)))).trans (le_add_of_nonneg_right
      (norm_nonneg (fderiv ℝ (fderiv ℝ w) x)))

theorem uniform_zero (h : CapRoughData P δ u b r A)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hδ : δ<0) (hb : ∀ n, Bounded (P n) δ M (u n)) (hr : 0<r)
    {K : Set R} (hk : IsCompact K) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ i x, x ∈ K →
      size (A n i) (realCap (P n) δ (u n) (b n) i) x < ε := by
  apply eventually_all.mpr
  intro i
  by_contra hf
  have freq := not_eventually.mp hf
  have bad : ∃ᶠ n in atTop, ∃ x ∈ K, ε ≤ size (A n i) (realCap (P n) δ (u n) (b n) i) x := by
    refine freq.mono fun n hn => ?_
    push_neg at hn
    exact hn
  obtain ⟨φ,hφ,H⟩ := extraction_of_frequently_atTop bad
  choose x hx B using H
  obtain ⟨p,_,ψ,hψ,hx'⟩ := hk.tendsto_subseq hx
  obtain ⟨ξ,v,hξ,g,conv⟩ := (h.subseq (hφ.comp hψ)).extract
  let θ := (φ ∘ ψ) ∘ ξ
  have hm : StrictMono θ := (hφ.comp hψ).comp hξ
  have t := hm.tendsto_atTop
  have a := ha.comp t
  have sep := hS.comp t
  have wt : ∀ n, Bounded (P (θ n)) δ M (u (θ n)) := fun n => hb _
  have point := hx'.comp hξ.tendsto_atTop
  have norm := g.marked_value a sep hδ wt hr i point
  have zero : v i = fun _ => 0 := funext (g.zero a sep hδ wt hr i)
  have t₀ := ((conv i).value.along point).norm
  have t₁ := (continuous_norm (E:=R →L[ℝ] R)).continuousAt.tendsto.comp ((conv i).first.along point)
  have t₂ := (continuous_norm (E:=R →L[ℝ] R →L[ℝ] R)).continuousAt.tendsto.comp ((conv i).second.along point)
  have l := ((norm.add t₀).add t₁).add t₂
  have c : ε ≤ (0:ℝ) + ‖v i p‖ + ‖fderiv ℝ (v i) p‖ +
      ‖fderiv ℝ (fderiv ℝ (v i)) p‖ :=
    ge_of_tendsto l (Eventually.of_forall fun n => B (ψ (ξ n)))
  simp [zero] at c
  exact he.not_ge (c.trans_eq (@norm_zero (R →L[ℝ] R →L[ℝ] R) _))

end CapRoughData

end Ricci5.Kummer.Concentration
