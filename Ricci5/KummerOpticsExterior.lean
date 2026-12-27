import Ricci5.KummerOpticsOuter

/-! # Exterior control with inequalities alone and a freely moving center -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

open Outside (ρ component project duration)
open Lens (zoom)
open Microscope (atTime Focus)
variable (w : GroupData (L:=L) e p n)
variable {σ δ g₀ : ℕ → ℝ} {X : ℕ → E} {s C₀ C₁ : ℝ}

theorem pick (m : ∀ᶠ i in p, OuterPoint (w.index i) (σ i) (X i)) :
    ∃ q : ∀ i, Probe (w.index i), ∀ᶠ i in p, (q i).t = σ i ∧ (q i).x = X i := by
  classical
  refine ⟨fun i => if h : OuterPoint (w.index i) (σ i) (X i) then ⟨σ i,X i,h⟩
    else Classical.arbitrary _,?_⟩
  filter_upwards [m] with i h
  simp [h]

theorem exterior (k : Timed p T (time w) σ δ z) (t : 0 < T)
    (m : Exterior w σ δ g₀ X z) (b : Bool) (j : J) :
    Good p T L.p.α z b (window w σ δ g₀ X b j) := by
  obtain ⟨q,h⟩ := pick w m.valid
  obtain ⟨C,d⟩ := m.bound
  obtain ⟨M,e⟩ := m.cost
  obtain ⟨r,_,v⟩ := ultra_compact (p:=p) (u:=fun i => δ i/(q i).radius)
    (isCompact_Icc (a:=0) (b:=C/shrink L)) (by
      filter_upwards [k.pos,h,d] with i a u c
      refine ⟨div_nonneg a.le (q i).positive.le,(div_le_iff₀ (q i).positive).mpr ?_⟩
      rw [Probe.radius,span,u.2,←mul_assoc,div_mul_cancel₀ _ (shrink_pos L).ne']
      exact c)
  obtain ⟨s,_,u⟩ := ultra_compact (p:=p)
    (u:=fun i => g₀ i * weight L c (q i).t (q i).x)
    (isCompact_Icc (a:=-M) (b:=M)) (by
      filter_upwards [h,e] with i a u
      rw [a.1,a.2]; exact abs_le.mp u)
  exact probe w k t q (h.mono fun _ e => e.1) (h.mono fun _ e => e.2) v u b j

end Ricci5.Optics
