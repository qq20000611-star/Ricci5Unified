import Ricci5.KummerALEAxial
import Ricci5.KummerALEProjection

/-! # From the true metric pairings of moving tensors to the shell integrand -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

def pair (g A B : Mat4) := Matrix.trace ((g⁻¹*Aᵀ)*(g⁻¹*B))

theorem raise (c : IsUnit C.det) (D : Mat4) :
    (Cᵀ * C)⁻¹ * inBasis C D = C⁻¹ * D * C := by
  have u : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  simp only [inBasis,Matrix.mul_inv_rev,Matrix.mul_assoc,←Matrix.mul_assoc (Cᵀ)⁻¹ Cᵀ,
    Matrix.nonsing_inv_mul _ u,Matrix.one_mul]

theorem pair_basis (c : IsUnit C.det) (D L : Mat4) :
    pair (Cᵀ*C) (inBasis C D) (inBasis C L) = ∑ i, ∑ j, D i j * L i j := by
  have e : (inBasis C D)ᵀ = inBasis C Dᵀ := by
    simp only [inBasis,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [pair,e,raise c,raise c]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc C C⁻¹,Matrix.mul_nonsing_inv _ c,Matrix.one_mul]
  rw [Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ c,Matrix.mul_one]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_comm

def test (a : ℝ) (v : Spin) (G : Space4 → Mat4) (x : Space4) :=
  let q := fromEuler a x
  pair (sym (a^2) q) (TT (a^2) v q) (G q)

def radialValue (a : ℝ) (v : Spin) (M : ℝ → Mat4) (r : ℝ) :=
  ∑ i, ∑ j, (modeAmplitude a r • tensor v) i j * M r i j

theorem radial_test (ha : 0 < a) (p : x ∈ chart a)
    {M : ℝ → Mat4} (e : ∀ y ∈ chart 0, G y = inBasis (E (a^2) y) (M (rad (a^2) (y 0)))) :
    test a v G x = radialValue a v M (x 0) := by
  have m := from_mem ha p
  simp only [test,TT,sym,mode]
  rw [e _ m,pair_basis (E_invert (sq_pos_of_pos ha) m)]
  unfold amp
  rw [show fromEuler a x 0 = discRoot a (x 0) from rfl,to_from_rad ha p.1]
  rfl

end Ricci5.ALE
