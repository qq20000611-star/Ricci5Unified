import Ricci5.KummerMassFunctions
import Ricci5.KummerCompactSlice

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform bounds on all joint jets by restriction from a compact
set of auxiliary parameters. Neither shrinking the area radius with
the order nor fixing the weights away from the boundary is necessary. -/
noncomputable section
open Metric Set
namespace Ricci5.Kummer.RealGeometry

def MassJetBound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Tip → ℝ) → F) (u : Tip → ℝ) (D : ℕ → ℝ) : Prop :=
  ContDiffAt ℝ (⊤ : ℕ∞) f u ∧ ∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ D n

theorem mass_uniform_bounds {c C : ℝ} (hc : 0 < c) :
    ∃ D G H : ℕ → ℝ,
      (∀ n, 0 < D n ∧ 0 < G n ∧ 0 < H n) ∧
      ∀ z ∈ Icc c C, ∀ w ∈ massBody, ∀ u ∈ closedBall (0:Tip → ℝ) (c * (Real.pi/8)),
      MassJetBound (fun v => massScales ((z,w),v)) u D ∧
      MassJetBound (fun v => massFactor ((z,w),v)) u G ∧
      MassJetBound (fun v => (massFactor ((z,w),v))⁻¹) u H := by
  let K := Icc c C ×ˢ massBody
  let U := closedBall (0:Tip → ℝ) (c * (Real.pi/8))
  have hk : IsCompact K := isCompact_Icc.prod massBody_compact
  have hu : IsCompact U := isCompact_closedBall _ _
  have sm (x : MassData) (h : x ∈ K ×ˢ U) :
      ContDiffAt ℝ (⊤ : ℕ∞) massFactor x ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (massFactor z)⁻¹) x ∧
      ContDiffAt ℝ (⊤ : ℕ∞) massScales x := by
    have pos : 0 < x.1.1 := hc.trans_le h.1.1.1
    apply mass_smooth pos h.1.2
    have bound : ‖x.2‖ ≤ c * (Real.pi/8) := by
      simpa only [U,mem_closedBall,dist_zero_right] using h.2
    rw [mem_closedBall,dist_zero_right,massInput,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    exact bound.trans (mul_le_mul_of_nonneg_right h.1.1.1 (by positivity))
  obtain ⟨D,hD,d⟩ := compact_slice_bounds (f:=massScales) hk hu (fun x h => (sm x h).2.2)
  obtain ⟨G,hG,g⟩ := compact_slice_bounds (f:=massFactor) hk hu (fun x h => (sm x h).1)
  obtain ⟨H,hH,j⟩ := compact_slice_bounds (f:=fun x => (massFactor x)⁻¹) hk hu
    (fun x h => (sm x h).2.1)
  exact ⟨D,G,H,fun n => ⟨hD n,hG n,hH n⟩,fun z hz w hw u hit =>
    ⟨d (z,w) ⟨hz,hw⟩ u hit,g (z,w) ⟨hz,hw⟩ u hit,j (z,w) ⟨hz,hw⟩ u hit⟩⟩

end Ricci5.Kummer.RealGeometry
