import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! B3. Metric-orthogonal representative in an affine space u + P
of a real Hilbert space. In the application P is the closure of exact
forms and G represents the changed inner product relative to the
fixed one. The local result uses no inverse on the varying subspace. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : Submodule ℝ H) [P.HasOrthogonalProjection]

abbrev End (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] := H →L[ℝ] H

def adjusted (G : End H) : End H := 1 + P.starProjection * (G-1)

def standard (u : H) := u-P.starProjection u

def represents (G : End H) (u w : H) : Prop := w-u ∈ P ∧ G w ∈ Pᗮ

def representative (G : End H) (u : H) :=
  Ring.inverse (adjusted P G) (standard P u)

@[simp] theorem adjusted_one : adjusted P 1=1 := by simp [adjusted]

@[simp] theorem representative_one (u : H) : representative P 1 u=standard P u := by
  simp [representative]

theorem adjusted_apply (G : End H) (w : H) :
    adjusted P G w=standard P w+P.starProjection (G w) := by
  simp only [adjusted,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,standard]
  abel

theorem class_iff {u w : H} : w-u ∈ P ↔ standard P w=standard P u := by
  rw [← P.starProjection_eq_self_iff,map_sub,standard,standard]
  conv_lhs => rw [eq_comm,← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  have e : w-u-(P.starProjection w-P.starProjection u)=w-P.starProjection w-(u-P.starProjection u) := by abel
  rw [e]

theorem represents_iff {G : End H} {u w : H} :
    represents P G u w ↔ adjusted P G w=standard P u := by
  rw [represents,class_iff,adjusted_apply,← P.starProjection_apply_eq_zero_iff]
  have q (x : H) : P.starProjection (standard P x)=0 :=
    P.starProjection_apply_eq_zero_iff.mpr (P.sub_starProjection_mem_orthogonal x)
  constructor
  · rintro ⟨e,h⟩
    rw [h,add_zero,e]
  · intro e
    have z := congrArg P.starProjection e
    rw [map_add,q,q,zero_add,P.starProjection_eq_self_iff.mpr
      (P.starProjection_apply_mem (G w))] at z
    exact ⟨by rwa [z,add_zero] at e,z⟩

theorem solved {G : End H} (g : IsUnit (adjusted P G)) (u : H) :
    represents P G u (representative P G u) := by
  rw [represents_iff,representative,← ContinuousLinearMap.mul_apply,
    Ring.mul_inverse_cancel _ g,ContinuousLinearMap.one_apply]

theorem unique {G : End H} (g : IsUnit (adjusted P G)) {u w : H}
    (h : represents P G u w) : w=representative P G u := by
  rw [represents_iff] at h
  rw [representative,← h,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ g,
    ContinuousLinearMap.one_apply]

theorem local_units {G : ℝ → End H} {t : ℝ} (e : G t=1) (c : ContinuousAt G t) :
    ∀ᶠ s in 𝓝 t, IsUnit (adjusted P (G s)) := by
  have d : ContinuousAt (fun s => adjusted P (G s)) t :=
    continuousAt_const.add (continuousAt_const.mul (c.sub continuousAt_const))
  exact d (Units.isOpen.mem_nhds (show IsUnit (adjusted P (G t)) by rw [e,adjusted_one]; exact isUnit_one))

theorem local_exists_unique {G : ℝ → End H} {t : ℝ} (e : G t=1) (c : ContinuousAt G t) :
    ∀ᶠ s in 𝓝 t, ∀ u : H, ∃! w, represents P (G s) u w := by
  filter_upwards [local_units P e c] with s h
  exact fun u => ⟨_,solved P h u,fun _ hw => unique P h hw⟩

end Ricci5.PeriodMoments.Harmonic
