import Ricci5.KummerOrbitHolderBootstrap

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set Labels} {f : Labels → E} {β L : ℝ}

theorem ParallelPower.double (h : ParallelPower f S β L) {u p : Labels}
    (hu : u ∈ S) (hv : u+p ∈ S) (hw : u+(2:ℝ) • p ∈ S) (hp : 0 < ‖p‖)
    (small : 2*‖p‖ ≤ 1) :
    2 * ‖f (u+p)-f u‖ ≤ ‖f (u+(2:ℝ) • p)-f u‖ + L*(2*‖p‖)^β := by
  have a : dist (u+p) u ≤ 2*‖p‖ := by rw [dist_eq_norm,add_sub_cancel_left];linarith
  have b : dist (u+(2:ℝ) • p) u ≤ 2*‖p‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul];norm_num
  have t := h _ ⟨by positivity,small⟩ u hu u hu (by rw [dist_self];positivity)
    _ hv a _ hv a _ hw b (by rw [two_smul];abel)
  have id : (2:ℝ) • (f (u+p)-f u) =
      (f (u+(2:ℝ) • p)-f u) + ((f (u+p)-f u)-(f (u+(2:ℝ) • p)-f (u+p))) := by
    rw [two_smul];abel
  rw [←show ‖(2:ℝ) • (f (u+p)-f u)‖ = 2 * ‖f (u+p)-f u‖ by rw [norm_smul];norm_num,id]
  exact (norm_add_le _ _).trans (add_le_add le_rfl t)

theorem doubling_constant {ρ N : ℝ} (rp : 0 < ρ) (np : 0 ≤ N)
    (bp : β ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ N ≤ C * ρ^β ∧ (C+L)*2^β ≤ 2*C := by
  have a : (2:ℝ)^β < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) bp.2
  let C := max (N / ρ^β) (L*2^β / (2-2^β))
  have h : L*2^β ≤ C * (2-2^β) :=
    (div_le_iff₀ (sub_pos.mpr a)).mp (le_max_right _ _)
  exact ⟨C,le_trans (by positivity) (le_max_left _ _),
    (div_le_iff₀ (by positivity : 0 < ρ^β)).mp (le_max_left _ _),by linarith⟩

theorem ParallelPower.first (h : ParallelPower f S β L) {C ρ N : ℝ}
    (rp : 0 < ρ) (rs : 2*ρ ≤ 1) (bp : 0 < β)
    (cp : 0 ≤ C) (far : N ≤ C * ρ^β) (step : (C+L)*2^β ≤ 2*C)
    {u : Labels} (hu : u ∈ S) (sub : closedBall u (2*ρ) ⊆ S)
    (bd : ∀ w ∈ S, ‖f w-f u‖ ≤ N) (p : Labels) (hv : u+p ∈ S) :
    ‖f (u+p)-f u‖ ≤ C*‖p‖^β := by
  by_cases z : p = 0
  · subst p;simp [Real.zero_rpow bp.ne']
  have pos := norm_pos_iff.mpr z
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (ρ/‖p‖) (by norm_num : (1:ℝ)<2)
  replace hn := (div_lt_iff₀ pos).mp hn
  clear z
  induction n generalizing p with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact (bd _ hv).trans (far.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow rp.le hn.le bp.le) cp))
  | succ n ih =>
    by_cases big : ρ ≤ ‖p‖
    · exact (bd _ hv).trans (far.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow rp.le big bp.le) cp))
    have eq : ‖(2:ℝ) • p‖ = 2*‖p‖ := by rw [norm_smul];norm_num
    have hw : u+(2:ℝ) • p ∈ S := sub (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,eq];linarith)
    rw [pow_succ,mul_assoc,←eq] at hn
    have t := ih _ hw (by rw [eq];positivity) hn
    rw [eq,Real.mul_rpow (by norm_num) pos.le] at t
    have l := h.double hu hv hw pos (by linarith)
    rw [Real.mul_rpow (by norm_num) pos.le] at l
    nlinarith only [l,t,mul_le_mul_of_nonneg_right step (Real.rpow_nonneg pos.le β)]

end Ricci5.Kummer.Forms.IndependentMarking
