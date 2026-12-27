import Ricci5.KummerEchoResponse

/-! # All feedback coefficients vanish after applying the observation cost -/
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

omit [FlatShape] in
theorem action {Y₀ : Type} (F : ℕ → Y → Spin →ₗ[ℝ] (Y₀ → ℝ)) (P : ℕ → Y → Spin)
    (h : ∀ i, Decays p T α (fun n y => P n y i) z) (j : Y₀)
    (a : ∀ i, Controlled p T α (fun n y => F n y (Spatial.unit i) j) z) :
    Decays p T α (fun n y => F n y (P n y) j) z := by
  apply (Decays.total fun i => (h i).mul (a i)).congr
  filter_upwards with x
  have q := congrArg (F x.1 x.2) (Spatial.expand (P x.1 x.2))
  rw [map_sum] at q
  have b := congrFun q j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm] at b ⊢
  exact b

include m
theorem signal_decay (i₀ : Tip) (j : Fin 3) :
    Decays p T L.p.α (fun i y => g i * signal w σ δ θ i₀ i y j) z := by
  obtain ⟨v,k,h⟩ := track m
  have b := action (fun i y => Transverse.rotation (period w σ δ θ z i y))
    (fun i y => g i • response w σ δ θ i₀ i y) (response_decay m i₀) j
    (fun i => (h.comp (Transverse.rotation_reg (Mark.allowed k) (Spatial.unit i) j)).control)
  apply (b.mul (Controlled.const (-1))).congr
  filter_upwards with y
  have l : Transverse.rotation (period w σ δ θ z y.1 y.2) =
      Transverse.rotation (spin w σ δ θ y.1 y.2) := by
    apply LinearMap.ext
    intro u
    change Recenter.rotate _ u = Recenter.rotate _ u
    rw [Recenter.rotate,Recenter.rotate,period,PeriodFrame.lift_scale _
      (inv_pos.mpr (sq_pos_of_pos (Rescaling.positive _ _ _ _ _ _)))]
  rw [l,map_smul,Pi.smul_apply,smul_eq_mul,signal_eq,Pi.neg_apply,neg_one_mul,mul_neg]

end Ricci5.Echo
