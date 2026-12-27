import Ricci5.KummerSmallFrechetBounds

/-! The two terms entering the derivative of a scalar multiple of a
weighted family. Contraction with a direction in the unit ball costs
one derivative and preserves the small factor, including at scale zero. -/
namespace Ricci5.Kummer.RealGeometry

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u h : X}

theorem direction_contraction_jets {w : X → W} (hh : ‖h‖ ≤ 1)
    (dw : ContDiffAt ℝ (⊤ : ℕ∞) w u) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => fderiv ℝ w v h) u ∧
    ∀ n, ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ w v h) u‖ ≤
      ‖iteratedFDeriv ℝ (n+1) w u‖ := by
  have sm : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ w) u := dw.fderiv_right (by simp)
  refine ⟨sm.clm_apply contDiffAt_const, fun n => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const sm (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hh

theorem raise_input_jets {φ : X → ℝ} {w : X → W} {D C : ℕ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hh : ‖h‖ ≤ 1) (dφ : ContDiffAt ℝ (⊤ : ℕ∞) φ u)
    (dw : ContDiffAt ℝ (⊤ : ℕ∞) w u)
    (bφ : ∀ n, ‖iteratedFDeriv ℝ n φ u‖ ≤ D n)
    (bw : ∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => fderiv ℝ φ v h • w v) u ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => fderiv ℝ w v h) u ∧
    ∀ n, ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ φ v h • w v) u‖ ≤
        frechetSmulCost (fun j => D (j+1)) C n * a ∧
      ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ w v h) u‖ ≤ C (n+1) * a := by
  obtain ⟨sφ,eφ⟩ := direction_contraction_jets hh dφ
  obtain ⟨sw,ew⟩ := direction_contraction_jets hh dw
  refine ⟨sφ.smul dw, sw, fun n => ⟨?_, (ew n).trans (bw (n+1))⟩⟩
  exact small_smul_bound (M:=fun j => D (j+1)) sφ dw ha
    (fun j => (eφ j).trans (bφ (j+1))) bw n

end Ricci5.Kummer.RealGeometry
