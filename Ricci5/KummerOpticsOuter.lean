import Ricci5.KummerOpticsFlat

/-! # Exterior two-jets and vanishing forcing when the recentered point is regular -/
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

omit [FlatShape] in
theorem cancellation (b : Bool) (m : 0 < R) (p : 0 < t) (u v f : ℝ) :
    factor b (u/R)*(v*t)*(factor b R*(t⁻¹*f)) = factor b u*v*f := by
  rw [factor_div]
  have q := factor_pos b m
  field_simp

theorem probe (k : Timed p T (time w) σ δ z) (t : 0 < T) (q : ∀ i, Probe (w.index i))
    (h : ∀ᶠ i in p, (q i).t = atTime (σ i) (δ i) z)
    (d : ∀ᶠ i in p, (q i).x = shiftAt (X i) (δ i) z)
    (u : Tendsto (fun i => δ i/(q i).radius) p (𝓝 r))
    (v : Tendsto (fun i => g₀ i * weight L c (q i).t (q i).x) p (𝓝 s)) (b : Bool) (j : J) :
    Good p T L.p.α z b (window w σ δ g₀ X b j) := by
  have a := recenter w (fun i => Sum.inl (q i)) k t h u u (φ:=relative z.2)
    (by unfold relative; fun_prop) (by simp [relative]) b j
  have g := ((factor_cont b).continuousAt.tendsto.comp u).mul v
  apply (a.factor g L.p.holder t).congr
  filter_upwards [joint_fst.eventually d] with y l
  rw [rechart_eq w q z _ l]
  exact cancellation b (q y.1).positive (weight_pos L c (q y.1).t (q y.1).valid.regular) _ _ _

structure Exterior (σ δ g₀ : ℕ → ℝ) (X : ℕ → E) (z : Y) : Prop where
  valid : ∀ᶠ i in p, OuterPoint (w.index i) (atTime (σ i) (δ i) z) (shiftAt (X i) (δ i) z)
  bound : ∃ C, ∀ᶠ i in p, δ i ≤ C * ρ (shiftAt (X i) (δ i) z)
  cost : ∃ C, ∀ᶠ i in p, |g₀ i * weight L c (atTime (σ i) (δ i) z)
    (shiftAt (X i) (δ i) z)| ≤ C

end Ricci5.Optics
