import Ricci5.KummerNeckSymbol

/-! # The neck limit vanishes, also along sequences of observation points -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}

variable {f : ∀ i, Focus (w.index i)}
namespace Stretch
variable (k : Stretch w σ δ f b T t)
include k

theorem model (d : Scene L c n) :
    ∃ P, Untwist.Model P b T ((shrink L ^ 2)⁻¹ * 2^(c+1))
      (fun j => limit p (data w σ δ f j)) := by
  obtain ⟨P,h,u⟩ := k.symbol
  refine ⟨P,h,by positivity,fun z m => k.estimate m,k.cont,?_,?_,fun g x a => k.start g a⟩
  · intro z m j
    have q := (k.convergence m j).regular
    exact ⟨q.space,q.time⟩
  intro z m j
  exact (k.point m).limit d (k.age.window m.1 m.2.1) (u z m) j

theorem zero (d : Scene L c n) (m : z ∈ Pipe.inside b T) {Z : ℕ → Y}
    (a : Tendsto Z p (𝓝 z)) (j : J) : Tendsto (fun i => data w σ δ f j i (Z i)) p (𝓝 0) := by
  obtain ⟨P,h⟩ := k.model d
  have q := h.zero (z:=z) ⟨m.1,fun e => (m.2.1 e).le,m.2.2⟩ j
  rw [←q]
  exact ((k.control m j).germ L.p.holder).comp (tendsto_id.prodMk a)

end Stretch

end Ricci5.Neck
