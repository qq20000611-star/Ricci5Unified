import Ricci5.FirstKind

/-! Splitting the inverse-metric pairing into the dual pairing of the
tangent hyperplane and its one normal component. The off-diagonal entries
of the ambient matrix are unrestricted. -/

noncomputable section
open Matrix
namespace Ricci5.LocalMetric

theorem principal_posDef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {G : Matrix n n ℝ} (h : G.PosDef) (e : m ↪ n) : (G.submatrix e e).PosDef := by
  exact h.submatrix e.injective

theorem metric_diag_pos {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ}
    (h : G.PosDef) (i : n) : 0 < G i i := by
  exact h.diag_pos

def planeGram {n : Type*} (G : Matrix n n ℝ) (i j : n) : ℝ := G i i * G j j - (G i j)^2

theorem planeGram_pos {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ} (h : G.PosDef)
    {i j : n} (hij : i ≠ j) : 0 < planeGram G i j := by
  let e : Fin 2 ↪ n :=
    ⟨![i,j], fun k l => by fin_cases k <;> fin_cases l <;> simp [hij, Ne.symm hij]⟩
  have hd := (principal_posDef h e).det_pos
  change 0 < (G.submatrix e e).det at hd
  rw [Matrix.det_fin_two] at hd
  change 0 < G i i * G j j - G i j * G j i at hd
  simpa only [planeGram, sq, real_metric_symm h j i] using hd

variable {d : ℕ}
abbrev tangents (G : CoordinateMatrix (d+1)) : CoordinateMatrix d := G.submatrix Fin.succ Fin.succ
def tailCov (u : CoordinateSpace (d+1)) : CoordinateSpace d := fun i => u i.succ

theorem tangents_posDef {G : CoordinateMatrix (d+1)} (h : G.PosDef) : (tangents G).PosDef :=
  principal_posDef h ⟨Fin.succ, Fin.succ_injective _⟩

/-- The shift raises the mixed metric entry using just the fibre metric. -/
def sliceShift (G : CoordinateMatrix (d+1)) : CoordinateSpace d :=
  (tangents G)⁻¹ *ᵥ fun i => G i.succ 0

def normalCoeff (G : CoordinateMatrix (d+1)) (u : CoordinateSpace (d+1)) : ℝ :=
  (G⁻¹ *ᵥ u) 0 / Real.sqrt (G⁻¹ 0 0)

private theorem tail_solution {G : CoordinateMatrix (d+1)} (h : G.PosDef) (v : CoordinateSpace (d+1)) :
    tailCov (G⁻¹ *ᵥ v) = (tangents G)⁻¹ *ᵥ tailCov v - (G⁻¹ *ᵥ v) 0 • sliceShift G := by
  let V := G⁻¹ *ᵥ v
  have hV : G *ᵥ V = v := by
    dsimp only [V]
    rw [Matrix.mulVec_mulVec, G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h.det_pos.ne'), Matrix.one_mulVec]
  have ht : (tangents G) *ᵥ tailCov V = tailCov v - V 0 • (fun i : Fin d => G i.succ 0) := by
    funext i
    have hh := congrFun hV i.succ
    change (∑ k, G i.succ k * V k) = v i.succ at hh
    rw [Fin.sum_univ_succ] at hh
    change (∑ k : Fin d, G i.succ k.succ * V k.succ) = v i.succ - V 0 * G i.succ 0
    linarith
  have hh := congrArg (fun w => (tangents G)⁻¹ *ᵥ w) ht
  simpa only [Matrix.mulVec_mulVec, (tangents G).nonsing_inv_mul
    (isUnit_iff_ne_zero.mpr (tangents_posDef h).det_pos.ne'), Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, sliceShift, V] using hh

private theorem dual_split_shift {G : CoordinateMatrix (d+1)} (h : G.PosDef) (u v : CoordinateSpace (d+1)) :
    dualPair G u v = dualPair (tangents G) (tailCov u) (tailCov v) +
      (u 0 - tailCov u ⬝ᵥ sliceShift G) * (G⁻¹ *ᵥ v) 0 := by
  change (∑ k, u k * (G⁻¹ *ᵥ v) k) = _
  rw [Fin.sum_univ_succ]
  change u 0 * (G⁻¹ *ᵥ v) 0 + tailCov u ⬝ᵥ tailCov (G⁻¹ *ᵥ v) = _
  rw [tail_solution h, dotProduct_sub, dotProduct_smul]
  unfold dualPair
  simp only [smul_eq_mul]
  ring

theorem normal_shift {G : CoordinateMatrix (d+1)} (h : G.PosDef) (u : CoordinateSpace (d+1)) :
    (G⁻¹ *ᵥ u) 0 = (u 0 - tailCov u ⬝ᵥ sliceShift G) * G⁻¹ 0 0 := by
  have htail : tailCov (Pi.single 0 (1:ℝ) : CoordinateSpace (d+1)) = 0 := by
    ext i
    simp [tailCov]
  have hs := dual_split_shift h u (Pi.single 0 1)
  rw [dualPair_symm h, dualPair, single_one_dotProduct, htail, dualPair, mulVec_zero, dotProduct_zero,
    zero_add, Matrix.mulVec_single_one] at hs
  exact hs

theorem dual_split {G : CoordinateMatrix (d+1)} (h : G.PosDef) (u v : CoordinateSpace (d+1)) :
    dualPair G u v = dualPair (tangents G) (tailCov u) (tailCov v) +
      normalCoeff G u * normalCoeff G v := by
  rw [dual_split_shift h]
  congr 1
  have hp := metric_diag_pos h.inv 0
  have hs := Real.sq_sqrt hp.le
  unfold normalCoeff
  rw [div_mul_div_comm, ← sq, hs, eq_div_iff hp.ne', normal_shift h u]
  ring

end Ricci5.LocalMetric
