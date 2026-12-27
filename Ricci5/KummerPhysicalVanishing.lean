import Ricci5.KummerExteriorControl
import Ricci5.KummerPhysicalAlternatives

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, the three concentration regimes. The consequence is uniform
on the actual Kummer surface. No choice of a maximum is an input. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
variable {P : ℕ → BackgroundScale} {H : ℕ → Energy} {u f : ℕ → OneForm}
  {g : ℕ → Tip → Bool → R → Mat} {m : ℕ → Tip → R → Mat}
  {ν M ε : ℝ} {e : ℕ → ℝ} {c : Tip → ℝ} {y : ℕ → Resolved}
variable {d : Tip → ℝ} {G : ℕ → R → Mat} {C : ℝ} {φ : ℕ → ℕ}


theorem CapControl.subseq (h : CapControl P ν H u f g c) (hm : StrictMono φ) :
    CapControl (P ∘ φ) ν (H ∘ φ) (u ∘ φ) (f ∘ φ) (g ∘ φ) c := by
  refine ⟨h.positive,fun n => h.equation (φ n),?_,fun b i => (h.bounds b i).subseq hm⟩
  intro b i K hk
  obtain ⟨t,ht,B⟩ := h.small b i K hk
  exact ⟨t ∘ φ,ht.comp hm.tendsto_atTop,hm.tendsto_atTop.eventually B⟩

theorem ConeControl.subseq (h : ConeControl P ν H u f m d) (hm : StrictMono φ) :
    ConeControl (P ∘ φ) ν (H ∘ φ) (u ∘ φ) (f ∘ φ) (m ∘ φ) d :=
  ⟨h.positive,fun n => h.equation (φ n),fun b ψ hψ => h.annuli b (φ ∘ ψ) (hm.comp hψ)⟩

theorem no_persistent_peak (N : Normalized P ν H u f M e) (A : CapControl P ν H u f g c)
    (B : ConeControl P ν H u f m d) (E : ExteriorControl P H u f G C)
    (he : 0<ε) (peak : ∀ᶠ n in atTop, ε ≤ size (P n) ν (H n) (u n) (y n)) : False := by
  obtain ⟨ψ,hψ,F⟩ := exterior_only A B N he peak
  exact (E.subseq hψ).exclude (N.subseq hψ) he (hψ.tendsto_atTop.eventually peak) F

theorem uniform_vanishing (N : Normalized P ν H u f M e) (A : CapControl P ν H u f g c)
    (B : ConeControl P ν H u f m d) (E : ExteriorControl P H u f G C) (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ y : Resolved, size (P n) ν (H n) (u n) y < ε := by
  by_contra hn
  obtain ⟨ψ,hψ,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have peaks (n : ℕ) : ∃ y, ε ≤ size (P (ψ n)) ν (H (ψ n)) (u (ψ n)) y := by
    simpa only [not_forall,not_lt] using! bad n
  choose y lower using peaks
  exact no_persistent_peak (y:=y) (N.subseq hψ) (A.subseq hψ) (B.subseq hψ) (E.subseq hψ)
    he (Eventually.of_forall lower)

end Physical
end Ricci5.Kummer.Concentration
