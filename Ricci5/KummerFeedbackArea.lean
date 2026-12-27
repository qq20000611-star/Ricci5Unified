import Ricci5.KummerFeedbackRate

/-! # Quantitative control of relative area derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Feedback

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Echo
open Kummer.Terminal
open Microscope (HasOrder)
variable {D : ℕ → ℝ}

variable (d : Rate w σ δ θ z D)
include m d

theorem product {s : Slot} {N : ℕ} (h : HasOrder s N) {F : ℕ → Y → Spin}
    (k : ∀ j, Controlled p T L.p.α (fun i y => F i y j) z) :
    Decays p T L.p.α (fun i y => D i * dot (F i y) (Echo.diff w σ δ θ s N i y)) z := by
  apply (dot_decay (q:=fun i y => D i • Echo.diff w σ δ θ s N i y) k (diff_rate m d h)).congr
  filter_upwards with y
  simpa only [one_smul,one_mul] using
    (dot_scale 1 (D y.1) (F y.1 y.2) (Echo.diff w σ δ θ s N y.1 y.2))

theorem change_time :
    Decays p T L.p.α (fun i y => D i * (δ i^2 * rate w σ δ θ bt i y)) z := by
  apply (product m d (s:=.t) (N:=2) (.inr ⟨.inl rfl,rfl⟩) (unit_control m)).congr
  filter_upwards [m.timed.maps] with y h
  exact congrArg (D y.1 * ·) (dot_first (band w σ δ θ y.1 y.2).pos
    (Echo.time (a:=w.index y.1) h (angle (θ y.1) (δ y.1) y.2)) _)

theorem change_linear :
    Decays p T L.p.α (fun i y => D i * (δ i * rate w σ δ θ bz i y)) z := by
  apply (product m d (s:=.z) (N:=1) (.inl ⟨rfl,rfl⟩) (unit_control m)).congr
  filter_upwards [m.timed.maps] with y h
  rw [Echo.diff,pow_one]
  exact congrArg (D y.1 * ·) (dot_first (band w σ δ θ y.1 y.2).pos
    (Echo.space (a:=w.index y.1) h (angle (θ y.1) (δ y.1) y.2)).1 _)

theorem change_second :
    Decays p T L.p.α (fun i y => D i * (δ i^2 * rate w σ δ θ bzz i y)) z := by
  have e₀ := diff_decay m (s:=.z) (N:=1) (.inl ⟨rfl,rfl⟩)
  have f := product m d (s:=.z) (N:=1) (.inl ⟨rfl,rfl⟩)
    (F:=Echo.diff w σ δ θ .z 1) (fun j => (e₀ j).controlled)
  have q := product m d (s:=.zz) (N:=2) (.inr ⟨.inr rfl,rfl⟩) (unit_control m)
  have k := change_linear m d
  apply ((f.add q).sub (k.mul (relative_z m).controlled)).congr
  filter_upwards [m.timed.maps] with y h
  rw [Echo.diff,Echo.diff,pow_one,mul_left_comm _ (D y.1),←_root_.sq,←mul_add,←mul_sub]
  exact congrArg (D y.1 * ·) (dot_second (band w σ δ θ y.1 y.2).pos
    (Echo.space (a:=w.index y.1) h (angle (θ y.1) (δ y.1) y.2)).2 _)

end Ricci5.Feedback
