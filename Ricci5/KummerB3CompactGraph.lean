import Ricci5.KummerB3GraphJets
import Ricci5.KummerB3Inverse
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix

/-! # Uniform control of the quadratic form on compact subsets of the graph chart -/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}
variable {u : Matrix I J ℝ} {A : I → H}

omit [DecidableEq J] in
theorem Half.positive (h : Half P e k 1 u A) : (gram u).PosDef := by
  have e1 : gram u = Matrix.gram ℝ A := by
    ext i j
    rw [Matrix.gram_apply,gram,Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply]
    simpa only [one_apply_eq_self,transpose_apply,mul_comm (u j _) (u i _)] using
      (h.pair h i j).symm
  rw [e1]
  apply Matrix.posDef_gram_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have a : ⟪∑ j, g j • A j,e i⟫ = 0 := by rw [hg,inner_zero_left]
  have b (j) : ⟪A j,e i⟫ = if j=i then 1 else 0 := h.own _ _
  simpa [sum_inner,real_inner_smul_left,b] using a

omit [Fintype I] [DecidableEq J] in
theorem Half.bound (h : Half P e k 1 u A) (i : I) : ‖A i‖^2 ≤ 1 := by
  have a := h.pair h i i
  rw [one_apply_eq_self,real_inner_self_eq_norm_sq,ite_eq_left_iff.mpr (by simp)] at a
  exact a.le.trans <| sub_le_self _ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

omit [DecidableEq J] in
def Chart (S : Set (Matrix I J ℝ)) := IsCompact S ∧ ∀ u ∈ S, (gram u).PosDef

omit [DecidableEq J] in
theorem Chart.inverse {S : Set (Matrix I J ℝ)} (h : Chart S) :
    ∃ L ≥ 0, ∀ u ∈ S, Entries.Size (gram u)⁻¹ L := by
  have cg : Continuous (gram (I := I) (J := J)) :=
    continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_transpose)
  have inv (u) (hu : u ∈ S) : ContinuousAt (fun m => (gram m)⁻¹) u := by
    apply (continuousAt_matrix_inv (gram u) _).comp cg.continuousAt
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext x; exact Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (h.2 _ hu).det_pos.ne'
  have entry (ij : I × I) :
      ∃ D, ∀ u ∈ S, |(gram u)⁻¹ ij.1 ij.2| ≤ D := by
    have ce : ContinuousOn (fun u => (gram u)⁻¹ ij.1 ij.2) S := fun u hu =>
      (((continuous_id (X := Matrix I I ℝ)).matrix_elem ij.1 ij.2).continuousAt.comp
        (inv u hu)).continuousWithinAt
    simpa [Real.norm_eq_abs] using h.1.exists_bound_of_continuousOn ce
  choose D hD using entry
  obtain ⟨K,hK⟩ := (finite_range D).bddAbove
  exact ⟨max 0 K,le_max_left _ _,fun u hu i j =>
    (hD (i,j) u hu).trans ((hK (mem_range_self _)).trans (le_max_right _ _))⟩

variable {Ω : Type*} {z : Zone Ω} {S : Set (Matrix I J ℝ)}
  {p v : Ω → Matrix I J ℝ} {r : Ω → ℝ}

omit [DecidableEq J] in
theorem Chart.quadratic (h : Chart S) (hr : ∀ x, 0 ≤ r x) (hit : ∀ x, p x ∈ S)
    (hp : MatBig z 1 p) (hv : MatBig z r v) :
    MatBig z (fun x => (r x)^2) (fun x => correction (p x) (v x)) := by
  obtain ⟨L,hl,k⟩ := h.inverse
  have hg : MatBig z 1 (fun x => gram (p x)) :=
    (MatBig.const z 1).sub (hp.unit_mul hp.transpose)
  have hi := hg.inverse (b := fun x => (gram (p x))⁻¹)
    (fun x => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.2 _ (hit x)).det_pos.ne'))
    hl (fun x => k _ (hit x))
  exact (((((hv.right hp.transpose hr).right hi hr).mul hv hr hr).smul (-2)).mono
    (fun x => (sq _).symm.le))

end Ricci5.Kummer.Projection.Graph
