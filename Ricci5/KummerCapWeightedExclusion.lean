import Ricci5.KummerCapSmallCorrection
import Ricci5.KummerCapPhysicalLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, lines 565–567, cap alternative. This uses the original weighted
lengths for both the input one-form and its rough Laplacian. No limit
field, subsequence, overlap, decay or reference norm estimate is assumed. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup
variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {ν r M : ℝ}
  {m : ℕ → Bool → R → Mat} {e : ℕ → ℝ}


open Function Metric

theorem weighted_uniform (hν : 0<ν) (hr : 0<r)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (small : SmallCorrection P r m)
    (reg : ∀ i, TailC2Bounds (fun n => realCap (P n) (-ν) (u n) (b n) i))
    (hb : ∀ᶠ n in atTop, PointBound (P n) ν (u n) (b n) (m n) M)
    (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, ForcingBound (P n) ν (u n) (b n) (m n) (e n))
    {K : Set C2} (hk : IsCompact K) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ i z, z ∈ K → ∀ f : affineDomain,
      CapHodgeScale.linear (P n).a z = f.val →
      weighted (P n) ν (u n) (b n) i (m n i) f < ε := by
  have H := data hν ha hS small reg he hf
  apply eventually_all.mpr
  intro i
  by_contra hn
  have bad : ∃ᶠ n in atTop, ∃ z ∈ K, ∃ f : affineDomain,
      CapHodgeScale.linear (P n).a z = f.val ∧
      ε ≤ weighted (P n) ν (u n) (b n) i (m n i) f := by
    apply (not_eventually.mp hn).mono
    intro n h
    push_neg at h
    exact h
  obtain ⟨φ,hφ,B⟩ := extraction_of_frequently_atTop bad
  choose z hz f eqn lower using B
  obtain ⟨p,_,ψ,hψ,hz'⟩ := hk.tendsto_subseq hz
  obtain ⟨ξ,v,hξ,g,_⟩ := (H.subseq (hφ.comp hψ)).extract
  let θ := (φ ∘ ψ) ∘ ξ
  have hm : StrictMono θ := (hφ.comp hψ).comp hξ
  have t := hm.tendsto_atTop
  have vanish : v i (coord p) = 0 :=
    physical_zero (P:=P ∘ θ) (u:=u ∘ θ) (b:=b ∘ θ) (m:=m ∘ θ)
      hν hr (ha.comp t) g (t.eventually hb) i _
  have point := hz'.comp hξ.tendsto_atTop
  have hx := (coord.continuous.tendsto _).comp point
  have lim := (g.covector i _ _ hx).length (g.metric i _ _ hx) (scaledCap_pos hr _).det_pos.ne'
  rw [vanish] at lim
  have w : Continuous (fun q : C2 => (1+fibreSquare q)^(ν/4)) :=
    (continuous_const.add EHMaximum.fibreSquare_smooth.continuous).rpow_const
      (fun q => Or.inl (add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg q)).ne')
  have c := ((w.tendsto _).comp point).mul lim
  have contra : ε ≤ (1+fibreSquare p)^(ν/4) * Dilation.dualLength (scaledCap r (coord p)) 0 := by
    apply ge_of_tendsto c
    apply Eventually.of_forall
    intro n
    let k := ψ (ξ n)
    exact (lower k).trans_eq (weighted_eq (P (φ k)) ν (u (φ k)) (b (φ k)) i (m (φ k) i)
      (f k) (z k) (eqn k))
  exact hε.not_ge (by simpa [Dilation.dualLength] using! contra)

end CapBlowup

end Ricci5.Kummer.Concentration
