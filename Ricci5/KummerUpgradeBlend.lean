import Ricci5.KummerUpgradeSmall

/-! # Preservation of positivity and smallness under truncation of the principal symbol -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

open Kummer.AxisChart Metric

def blend (q : Coeff J) (G : Field) : Coeff J where
  A i j z := (if i=j then 1 else 0) + G z * q.excess i j z
  B := q.B
  D := q.D

theorem blend_def (q : Coeff J) (G : Field) (i j : Ix) :
    (blend q G).excess i j = fun z => G z * q.excess i j z := by
  funext z
  simp [Coeff.excess,blend]

theorem retain (q : Coeff J) (h : G z = 1) (F : Field) :
    (blend q G).principal T F z = q.principal T F z := by
  simp [Coeff.principal,blend,Coeff.excess,h]

theorem flat_pos : AtlasHeat.Positive 1 := by
  refine ⟨fun i j => by simp [Matrix.one_apply,eq_comm],fun v h => ?_⟩
  simp only [form,Matrix.one_mulVec,dotProduct]
  obtain ⟨i,m⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,
    mul_self_pos.mpr (show v i ≠ 0 from m)⟩

theorem mix_pos {A : Square} (a : AtlasHeat.Positive A) (u : 0 ≤ t) (b : t ≤ 1) :
    AtlasHeat.Positive ((1-t) • (1:Square) + t • A) := by
  refine ⟨fun i j => by simp only [Matrix.add_apply,Matrix.smul_apply,flat_pos.1 i j,a.1 i j],
    fun v m => ?_⟩
  rw [form,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change 0 < (1-t)*form 1 v v + t*form A v v
  rcases u.eq_or_lt with r|r
  · rw [←r]; simpa using flat_pos.2 v m
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr b) (flat_pos.2 v m).le)
    (mul_pos r (a.2 v m))

theorem pos_blend (d : pos q z) (u : 0 ≤ G z) (b : G z ≤ 1) : pos (blend q G) z := by
  have e : mat (blend q G).A z = (1-G z) • (1:Square) + G z • mat q.A z := by
    ext i j
    simp only [mat_apply,blend,Coeff.excess,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul]
    ring
  rw [pos,e]
  exact mix_pos d u b

theorem blend_off (q : Coeff J) (h : G z = 0) : pos (blend q G) z := by
  have e : mat (blend q G).A z = (1:Square) := by ext i j; simp [blend,h,Matrix.one_apply]
  rw [pos,e]
  exact flat_pos

end Ricci5.Upgrade
