import Ricci5.KummerSchauderApproximation
import Ricci5.KummerWeightAlgebra
import Ricci5.KummerSourceAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The size of a smooth source obeys the triangle and homogeneity
laws. Passing to differences or scalar multiples of the approximating
sequences preserves both the uniform bound and the specified limit. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α F G : ℝ}

theorem readForm_sub (u v : Covector P) : readForm (u-v) = readForm u - readForm v := by
  funext x
  let L (w : Covector P) : StrongDual ℝ (SurfaceTangent x) :=
    (readReal w x).comp (complexTangent x).symm.toContinuousLinearMap
  have sub : L (u-v) = L u - L v := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  change StrongDual.extendRCLikeL (𝕜:=ℂ) (L (u-v)) = _
  rw [sub,map_sub]
  rfl

theorem readForm_smul (t : ℝ) (u : Covector P) : readForm (t • u) = t • readForm u := by
  funext x
  let L (w : Covector P) : StrongDual ℝ (SurfaceTangent x) :=
    (readReal w x).comp (complexTangent x).symm.toContinuousLinearMap
  have smul : L (t • u) = t • L u := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  change StrongDual.extendRCLikeL (𝕜:=ℂ) (L (t • u)) = _
  rw [smul,map_smul]
  rfl

theorem sourceSize_tests (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u : Covector P) :
    sourceSize P lo ha hb (read_smooth u) ≤ F ↔
      0 ≤ F ∧ atWeight (geometry P) (ν+2) (readForm u) F ∧
        SourceCharts P ν α (readForm u) F := by
  rw [sourceSize_iff]
  exact and_congr_right fun h => and_congr_left fun _ => (weight_iff P _ _ h).symm

theorem sourceSize_sub (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u v : Covector P) :
    sourceSize P lo ha hb (read_smooth (u-v)) ≤
      sourceSize P lo ha hb (read_smooth u) + sourceSize P lo ha hb (read_smooth v) := by
  obtain ⟨hf,a,b⟩ := (sourceSize_tests lo ha hb u).mp le_rfl
  obtain ⟨hg,c,d⟩ := (sourceSize_tests lo ha hb v).mp le_rfl
  rw [sourceSize_tests,readForm_sub]
  exact ⟨add_nonneg hf hg,weight_sub hf hg a c,b.sub d⟩

theorem sourceSize_smul (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (t : ℝ) (u : Covector P) :
    sourceSize P lo ha hb (read_smooth (t • u)) ≤ |t| * sourceSize P lo ha hb (read_smooth u) := by
  obtain ⟨hf,a,b⟩ := (sourceSize_tests lo ha hb u).mp le_rfl
  rw [sourceSize_tests,readForm_smul]
  exact ⟨mul_nonneg (abs_nonneg t) hf,weight_smul t hf a,b.smul_abs t⟩

theorem sourceSize_zero_iff (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u : Covector P) :
    sourceSize P lo ha hb (read_smooth u) = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hu := ((sourceSize_tests lo ha hb u).mp h.le).2.1
    apply read_injective
    rw [read_zero]
    exact (weight_zero_iff P _ _).mp hu
  · rintro rfl
    apply le_antisymm _ (sourceSize_nonneg _ _ _ _ _)
    simpa using sourceSize_smul lo ha hb 0 (0 : Covector P)

theorem sourceSize_smul_eq (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (t : ℝ) (u : Covector P) :
    sourceSize P lo ha hb (read_smooth (t • u)) = |t| * sourceSize P lo ha hb (read_smooth u) := by
  refine le_antisymm (sourceSize_smul lo ha hb t u) ?_
  by_cases ht : t = 0
  · rw [ht,abs_zero,zero_mul]
    exact sourceSize_nonneg _ _ _ _ _
  have h := sourceSize_smul lo ha hb t⁻¹ (t • u)
  rw [inv_smul_smul₀ ht, abs_inv, inv_mul_eq_div] at h
  rw [mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr ht)).mp h

theorem readForm_add (u v : Covector P) : readForm (u+v) = readForm u + readForm v := by
  funext y
  apply ContinuousLinearMap.ext
  intro w
  have h := congrArg (fun t : OneForm => t y w) (readForm_sub (u+v) v)
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

theorem sourceSize_add (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u v : Covector P) :
    sourceSize P lo ha hb (read_smooth (u+v)) ≤
      sourceSize P lo ha hb (read_smooth u) + sourceSize P lo ha hb (read_smooth v) := by
  rw [show u+v = u - (-1 : ℝ) • v by simp]
  exact (sourceSize_sub lo ha hb _ _).trans (by rw [sourceSize_smul_eq]; simp)

variable {lo : 0 < ν} {ha : 0 < α} {hb : α < 1} {u v : OneForm}

theorem BoundedApproximation.sub (hu : BoundedApproximation P lo ha hb F u)
    (hv : BoundedApproximation P lo ha hb G v) :
    BoundedApproximation P lo ha hb (F+G) (u-v) := by
  obtain ⟨a,ba,la⟩ := hu
  obtain ⟨b,bb,lb⟩ := hv
  refine ⟨fun n => a n - b n,fun n =>
    (sourceSize_sub lo ha hb _ _).trans (add_le_add (ba n) (bb n)),?_⟩
  intro y w
  simp only [readForm_sub]
  exact (la y w).sub (lb y w)

theorem BoundedApproximation.smul (hu : BoundedApproximation P lo ha hb F u) (t : ℝ) :
    BoundedApproximation P lo ha hb (|t| * F) (t • u) := by
  obtain ⟨a,ba,la⟩ := hu
  refine ⟨fun n => t • a n,fun n =>
    (sourceSize_smul lo ha hb _ _).trans (mul_le_mul_of_nonneg_left (ba n) (abs_nonneg t)),?_⟩
  intro y w
  simp only [readForm_smul]
  exact (la y w).const_smul t

end Ricci5.Kummer.RealGeometry
