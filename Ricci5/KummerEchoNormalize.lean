import Ricci5.KummerEchoActual
import Ricci5.KummerEchoHomogeneity

/-! # Decaying jet entries divided by the moving area -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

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

open Kummer.Terminal
open Microscope (HasOrder)
variable {P Q : ℝ → Spin} {D : Set ℝ} {u₀ u₁ u₂ : Spin} {a : Stage L}

def unit (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i : ℕ) (y : Y) :=
  (area w σ δ θ i y)⁻¹ • spin w σ δ θ i y

def diff (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (s : Slot) (N : ℕ) (i : ℕ) (y : Y) :=
  (δ i ^ N/area w σ δ θ i y) • jet w σ δ θ s i y

include m

theorem unit_control (j : Fin 3) :
    Controlled p T L.p.α (fun i y => unit w σ δ θ i y j) z := by
  obtain ⟨u,k,h⟩ := track m
  have q := ((gauge m).area.inv one_ne_zero).control
  have v := (h.comp (u:=fun x => x j) (by fun_prop)).control
  apply (q.mul v).congr
  filter_upwards with y
  rw [unit,period,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have f := Rescaling.positive w σ δ θ z y.1
  field_simp

theorem diff_decay {s : Slot} {N : ℕ} (h : HasOrder s N) (j : Fin 3) :
    Decays p T L.p.α (fun i y => diff w σ δ θ s N i y j) z := by
  have b := ((gauge m).area.inv one_ne_zero).control
  apply ((differentiated m h j).mul b).congr
  filter_upwards with y
  rw [diff,Pi.smul_apply,smul_eq_mul]
  have f := Rescaling.positive w σ δ θ z y.1
  field_simp

theorem first_dot {s : Slot} {N : ℕ} (h : HasOrder s N) :
    Decays p T L.p.α (fun i y => dot (unit w σ δ θ i y) (diff w σ δ θ s N i y)) z :=
  dot_decay (unit_control m) (diff_decay m h)

end Ricci5.Echo
