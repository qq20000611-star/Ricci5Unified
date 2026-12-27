import Ricci5.FibreDualSmooth
import Ricci5.EguchiHansonRealGram
import Ricci5.KummerComplexAtlas
import Ricci5.EguchiHansonMaximum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A covector transforms by pullback along the affine change of charts.
The corresponding norm transition follows from the metric, by testing
against the vector obtained by raising the covector index. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

open LocalMetric.ShiftedSlice.Bochner

def lengthSq (a : ℝ) (b : R → R) (p : C2) :=
  pair (gram a) b b (coord p)

def Overlap (b : Bool → R → R) : Prop :=
  ∀ i (p : C2), p.1≠0 → ∀ v : C2, b (!i) (coord (affineChange p)) ⬝ᵥ
    coord (fderiv ℂ affineChange p v) = b i (coord p) ⬝ᵥ coord v

theorem gram_energy (a : ℝ) (p v : C2) :
    coord v ⬝ᵥ (gram a (coord p) *ᵥ coord v) = CapMetric.energy (Q a p) 1 p v := by
  rw [gram_value,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    realPair,HermitianCoframe.diagonal,Complex.ofReal_re,frame_square]

theorem gram_change (a : ℝ) {p : C2} (hp : p.1≠0) (v : C2) :
    let w := coord (fderiv ℂ affineChange p v)
    w ⬝ᵥ (gram a (coord (affineChange p)) *ᵥ w) =
      coord v ⬝ᵥ (gram a (coord p) *ᵥ coord v) := by
  dsimp only
  rw [gram_energy,gram_energy,energy_change _ _ hp,Q,fibreSquare_change hp]
  rfl

theorem sharp_eq {G : Mat} (h : G.PosDef) (u : R) : G *ᵥ (G⁻¹ *ᵥ u)=u := by
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.one_mulVec]

theorem dual_test {G : Mat} (h : G.PosDef) (u v : R) :
    2*(u ⬝ᵥ v) - v ⬝ᵥ (G *ᵥ v) ≤ u ⬝ᵥ (G⁻¹ *ᵥ u) := by
  let w := G⁻¹ *ᵥ u
  have a : G *ᵥ w = u := sharp_eq h u
  have b : w ⬝ᵥ (G *ᵥ v)=u ⬝ᵥ v := by
    have s : Gᵀ=G := by ext i j; exact real_metric_symm h j i
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose,s,a]
  have c := h.posSemidef.dotProduct_mulVec_nonneg (v-w)
  rw [show star (v-w)=v-w by simp,Matrix.mulVec_sub,a,sub_dotProduct,
    dotProduct_sub,dotProduct_sub,b,dotProduct_comm w u,dotProduct_comm v u] at c
  change _ ≤ u ⬝ᵥ w
  linarith only [c]

theorem evaluate_length (ha : 0<a) (b : R → R) (p : C2) :
    ∃ v : C2, lengthSq a b p =
      2*(b (coord p) ⬝ᵥ coord v) - coord v ⬝ᵥ (gram a (coord p) *ᵥ coord v) := by
  refine ⟨coord.symm ((gram a (coord p))⁻¹ *ᵥ b (coord p)),?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply,sharp_eq (gram_positive ha _),
    dotProduct_comm _ (b (coord p)),lengthSq,pair,contract_dot]
  ring

theorem length_le {b : Bool → R → R} (ha : 0<a) (o : Overlap b) (i : Bool)
    {p : C2} (hp : p.1≠0) :
    lengthSq a (b i) p ≤ lengthSq a (b (!i)) (affineChange p) := by
  obtain ⟨v,hv⟩ := evaluate_length ha (b i) p
  rw [hv,← o i p hp v,← gram_change a hp v,lengthSq,pair,contract_dot]
  exact dual_test (gram_positive ha _) _ _

theorem length_compatible {b : Bool → R → R} (ha : 0<a) (o : Overlap b) :
    Compatible (fun i => lengthSq a (b i)) := by
  intro i p hp
  apply le_antisymm _ (length_le ha o i hp)
  simpa only [Bool.not_not,affineChange_twice hp] using!
    length_le ha o (!i) (p:=affineChange p) (inv_ne_zero hp)

end Ricci5.Kummer.EHMaximum.RealChart
