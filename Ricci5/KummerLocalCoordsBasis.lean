import Ricci5.KummerLocalCoordsCorrect

/-! # Quantitative nonsingularity and the heat equation for the corrected coordinate -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

open Matrix

theorem small_matrix {a : Square} (d : ∀ i j, |a i j| < 1/10) :
    IsUnit ((1:Mat)+mat a) := by
  apply mulVec_injective_iff_isUnit.mp
  intro v w l
  let x := v-w
  have u : ((1:Mat)+mat a) *ᵥ x = 0 := by rw [show x = v-w from rfl,mulVec_sub,l,sub_self]
  rw [add_mulVec,one_mulVec] at u
  obtain ⟨i,_,r⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have b : |x i| ≤ ∑ _j : Ix, (1/10)*|x i| := by
    conv => lhs; rw [show x i = -((mat a *ᵥ x) i) from
      eq_neg_of_add_eq_zero_left (congrFun u i),abs_neg]
    rw [mulVec,dotProduct]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j h => by
      rw [abs_mul]; exact mul_le_mul (d i j).le (r j h) (abs_nonneg _) (by norm_num)
  simp only [Finset.sum_const,Finset.card_univ,Ix,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at b
  apply sub_eq_zero.mp
  funext j
  exact abs_nonpos_iff.mp ((r j (Finset.mem_univ j)).trans (by linarith))

def coord (i : Ix) (y : Y) := y.2 i

theorem coord_second (k : Fraction α) (p : 0 < T) (i : Ix) :
    Second T α (coord i) z :=
  Second.c3 k p ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt.comp _ contDiffAt_snd)

theorem coord_ds (i j : Ix) (y : Y) :
    ds j (coord i) y = if i=j then 1 else 0 := by
  rw [ds,show slice (coord i) y.1 = (EuclideanSpace.proj i : E →L[ℝ] ℝ) from rfl,
    ContinuousLinearMap.fderiv]
  simp [e]

theorem coord_principal (T : ℝ) (q : Coeff J) (i : Ix) (y : Y) :
    q.principal T (coord i) y = 0 := by
  have c j : ds j (coord i) = (fun _ => if i=j then 1 else 0) := funext (coord_ds i j)
  have v (x : ℝ) (j : Ix) : ds j (fun _ => x) y = 0 := by
    simp [ds,show slice (fun _ => x) y.1 = (fun _ => x) from rfl]
  simp [Coeff.principal,c,v,rate,coord]

end Ricci5.LocalCoords
