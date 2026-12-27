import Ricci5.KummerExactPairStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A positive three-plane in real two-forms has negative definite
orthogonal complement. Two transverse null planes avoid diagonalization. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealCoordinates
open private entry entry_self entry_skew from Ricci5.KummerWedgeCoordinates

def wedgeRow (r s : Fin 3 → Fin 4) : Two →ₗ[ℝ] Period where
  toFun B k := B ![oriented (r k),oriented (s k)]
  map_add' _ _ := by funext k; rfl
  map_smul' _ _ := by funext k; rfl

def rowA := wedgeRow ![0,0,0] ![1,2,3]
def rowB := wedgeRow ![2,1,1] ![3,3,2]

theorem pf_rows (B : Two) :
    formPf B = rowA B 0 * rowB B 0 - rowA B 1 * rowB B 1 + rowA B 2 * rowB B 2 := rfl

theorem rows_zero {B : Two} (ha : rowA B = 0) (hb : rowB B = 0) : B = 0 := by
  have a (i) : B ![oriented (![0,0,0] i),oriented (![1,2,3] i)] = 0 := congrFun ha i
  have b (i) : B ![oriented (![2,1,1] i),oriented (![3,3,2] i)] = 0 := congrFun hb i
  have h (i j : Fin 4) : B ![oriented i,oriented j] = 0 := by
    have swap (u v) : B ![u,v] = -B ![v,u] := entry_skew B.toAlternatingMap v u
    have diag (u) : B ![u,u] = 0 := entry_self B.toAlternatingMap u
    fin_cases i <;> fin_cases j <;>
      first | exact diag _ | exact a 0 | exact a 1 | exact a 2 | exact b 0 | exact b 1 | exact b 2
            | rw [swap,neg_eq_zero]; first | exact a 0 | exact a 1 | exact a 2 | exact b 0 | exact b 1 | exact b 2
  have z : twoEvaluation B = 0 := by
    apply tangentBasis.ext
    intro i
    apply tangentBasis.ext
    intro j
    rw [tangentBasis_val,tangentBasis_val]
    exact h i j
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,←twoEvaluation_apply,z]
  rfl

private theorem annihilate_null_projection (R : Two →ₗ[ℝ] Period)
    (iso : ∀ B, R B = 0 → formPf B = 0) (L : Period →ₗ[ℝ] Two)
    (pos : ∀ v, v ≠ 0 → 0 < formPf (L v))
    {B : Two} (orth : ∀ v, formPfCross B (L v) = 0) (hn : 0 ≤ formPf B) :
    R B = 0 := by
  have inj : Injective (R.comp L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    exact (pos v h).ne' (iso (L v) hv)
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp inj) (R B)
  have hzero := iso (B - L v) (by rw [map_sub,sub_eq_zero]; exact hv.symm)
  have eq : formPf (B - L v) = formPf B + formPf (L v) - formPfCross B (L v) := by
    simp [formPfCross,formPf,pf,sub_eq_add_neg,ContinuousAlternatingMap.add_apply]
    ring
  rw [hzero,orth v] at eq
  have v0 : v = 0 := by
    by_contra h
    linarith [pos v h]
  rw [←hv,v0,map_zero]

theorem negative_complement (L : Period →ₗ[ℝ] Two) (pos : ∀ v, v ≠ 0 → 0 < formPf (L v))
    {B : Two} (orth : ∀ v, formPfCross B (L v) = 0) (hne : B ≠ 0) : formPf B < 0 := by
  by_contra! h
  apply hne
  exact rows_zero (annihilate_null_projection rowA (fun B hz => by simp [pf_rows B,hz]) L pos orth h)
    (annihilate_null_projection rowB (fun B hz => by simp [pf_rows B,hz]) L pos orth h)

end Ricci5.Kummer.Forms.IndependentMarking
