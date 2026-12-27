import Ricci5.KummerPhysicalConeEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common physical sequence for the two noncompact limits in B2.
The three scale limits and the two bounds are stated on K3. -/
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

structure Normalized (P : ℕ → BackgroundScale) (ν : ℝ) (H : ℕ → Energy)
    (u f : ℕ → OneForm) (M : ℝ) (e : ℕ → ℝ) : Prop where
  lo : 0<ν
  hi : ν<2
  collapse : Tendsto (fun n => (P n).a) atTop (𝓝 0)
  cutoff : Tendsto (fun n => (P n).S) atTop (𝓝 0)
  sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0)
  bound : ∀ᶠ n in atTop, SizeBound (P n) ν (H n) (u n) M
  force : ∀ᶠ n in atTop, SizeBound (P n) (ν+2) (H n) (f n) (e n)
  small : Tendsto e atTop (𝓝 0)

theorem Normalized.subseq (h : Normalized P ν H u f M e) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    Normalized (P ∘ φ) ν (H ∘ φ) (u ∘ φ) (f ∘ φ) M (e ∘ φ) :=
  ⟨h.lo,h.hi,h.collapse.comp hm.tendsto_atTop,h.cutoff.comp hm.tendsto_atTop,
    h.sep.comp hm.tendsto_atTop,hm.tendsto_atTop.eventually h.bound,
    hm.tendsto_atTop.eventually h.force,h.small.comp hm.tendsto_atTop⟩

structure CapControl (P : ℕ → BackgroundScale) (ν : ℝ) (H : ℕ → Energy) (u f : ℕ → OneForm)
    (g : ℕ → Tip → Bool → R → Mat) (c : Tip → ℝ) : Prop where
  positive : ∀ b, 0<c b
  equation : ∀ n, CapEquation (H n) (u n) (f n) (g n)
  small : ∀ b, CapBlowup.SmallCorrection P (c b) (fun n => g n b)
  bounds : ∀ b i, OpenC2Bounds univ (fun n => realCap (P n) (-ν) (u n) b i)

theorem CapControl.away (h : CapControl P ν H u f g c) (nrm : Normalized P ν H u f M e)
    (he : 0<ε) (peak : ∀ᶠ n in atTop, ε ≤ size (P n) ν (H n) (u n) (y n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (FlatMarks (P ∘ φ) (y ∘ φ) ∨ ConeMarks (P ∘ φ) (y ∘ φ)) := by
  refine CapBlowup.alternatives (g:=g) (u:=u) (M:=M) nrm.lo h.positive nrm.collapse
    nrm.cutoff nrm.sep h.small (fun b i p => h.bounds b i p (mem_univ p)) ?_ nrm.small ?_ he ?_
  · exact fun b => nrm.bound.mono fun n hn => (h.equation n).bound hn b
  · exact fun b => nrm.force.mono fun n hn => (h.equation n).force hn b
  · exact peak.mono fun n hn => (h.equation n).peak hn

end Physical
end Ricci5.Kummer.Concentration
