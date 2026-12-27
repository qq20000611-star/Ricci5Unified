import Ricci5.KummerSafetyCover

/-! # Uniform positivity for all observations along sequences approaching zero -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)} {R : ∀ i, Core (B i)}
    {v : ℕ → Tensor}
variable (e : (L.p.m : ℝ)+1/2 ≤ c+1) (k : 0 ≤ c)
    (m : Tendsto (fun i => (B i).l) p (𝓝[>] 0))
    (h : ∀ i, Convey.Expanded c (B i) (v i) (budget (B i).l))

omit [FlatShape] in
theorem every {A : ℕ → Type*} [∀ i, Nonempty (A i)] {Y : ∀ i, A i → Prop}
    (l : ∀ q : ∀ i, A i, ∀ᶠ i in p, Y i (q i)) : ∀ᶠ i in p, ∀ q, Y i q := by
  classical
  have f (i : ℕ) : ∃ q : A i, Y i q → ∀ u, Y i u := by
    by_cases b : ∀ u, Y i u
    · exact ⟨Classical.arbitrary _,fun _ => b⟩
    push Not at b
    obtain ⟨q,k⟩ := b
    exact ⟨q,fun h => (k h).elim⟩
  choose q w using f
  exact (l q).mono w

include e k m h
theorem sequence : ∀ᶠ i in p, Rhythm.Positive (B i) (v i) := by
  have f : ∀ᶠ i in p, ∀ q : Probe (B i), Definite (farBase q + far q (v i)) := by
    apply every
    intro P
    obtain ⟨g,u,y⟩ := far_limit m P
    exact stable y u (far_zero e k m h P)
  have t : ∀ᶠ i in p, ∀ q : Core (B i), Definite (capBase q + cap q (v i)) := by
    apply every
    intro P
    obtain ⟨g,u,y⟩ := cap_limit m P
    exact stable y u (cap_zero e m h P)
  exact (f.and t).mono fun _ b => cover b.1 b.2

end Ricci5.Safety
