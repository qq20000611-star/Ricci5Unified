import Ricci5.KummerAtlasHeatSchauder
import Ricci5.KummerA1FrameExists

/-! # Pointwise positive symbols admit a constant linear normalizing map -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

open Kummer.AxisChart Matrix
open scoped Matrix
abbrev Square := Matrix Ix Ix ℝ
abbrev BasisChange := E ≃L[ℝ] E

def Positive (A : Square) :=
  (∀ i j, A i j = A j i) ∧ ∀ v, v ≠ 0 → 0 < form A v v

theorem lower {A : Square} (p : Positive A) : ∃ m, 0 < m ∧ lowerBound A m := by
  let f : E → ℝ := fun v => form A v.ofLp v.ofLp
  have c : Continuous f := by
    unfold f
    simp only [form_eq]
    fun_prop
  have e (v : E) (h : v ∈ Metric.sphere 0 1) : 0 < f v := by
    apply p.2
    intro j
    have l : v = 0 := by ext i; exact congrFun j i
    simp [l] at h
  obtain ⟨m,d,q⟩ := (isCompact_sphere (0:E) 1).exists_forall_le' c.continuousOn e
  refine ⟨m,d,fun v => ?_⟩
  let w : E := WithLp.toLp 2 v
  by_cases r : v = 0
  · simp [r,form]
  have n : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => r (congrArg WithLp.ofLp h))
  have u : ‖w‖⁻¹ • w ∈ Metric.sphere 0 1 := by
    simp [norm_smul,inv_mul_cancel₀,n.ne']
  have b := q _ u
  have l : f (‖w‖⁻¹ • w) = form A v v / ‖w‖^2 := by
    change form A (‖w‖⁻¹ • v) (‖w‖⁻¹ • v) = _
    rw [form,mulVec_smul,smul_dotProduct,dotProduct_smul,form,smul_eq_mul,smul_eq_mul]
    ring
  rw [l] at b
  have a := (le_div_iff₀ (by positivity : 0 < ‖w‖^2)).mp b
  rw [EuclideanSpace.real_norm_sq_eq] at a
  exact a

theorem map_exists {A D : Square} (h : A * D = 1) :
    ∃ L : BasisChange, ∀ i j, L (e i) j = A j i := by
  let L : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin D)
    (by rw [Matrix.toEuclideanLin,←Matrix.toLpLin_mul,h,Matrix.toLpLin_one])
    (by rw [Matrix.toEuclideanLin,←Matrix.toLpLin_mul,mul_eq_one_comm.mp h,Matrix.toLpLin_one])
  refine ⟨L.toContinuousLinearEquiv,fun i j => ?_⟩
  change (A *ᵥ Pi.single i 1) j = _
  rw [Matrix.mulVec_single_one]; rfl

theorem normalize {A : Square} (p : Positive A) :
    ∃ L : BasisChange, ∀ i j, ∑ k, ∑ l, L (e k) i * (A k l * L (e l) j) =
      if i=j then 1 else 0 := by
  obtain ⟨m,d,q⟩ := lower p
  let G : MF Ix := fun i j _ => A i j
  have r : RM univ 0 0 G := fun _ _ => Reg.const _ _ _ _
  obtain ⟨D,_,w⟩ := r.orthonormal ⟨m,d,fun _ _ => q⟩ (fun _ _ => p.1)
  let H := mat D 0
  have h : Hᵀ * A * H = 1 := w 0 (mem_univ _)
  obtain ⟨L,u⟩ := map_exists (A:=Hᵀ) (D:=A*H) (by rwa [←Matrix.mul_assoc])
  refine ⟨L,fun i j => ?_⟩
  have v := congrArg (fun s : Square => s i j) h
  simp only [u,Matrix.transpose_apply]
  simpa only [form_columns,form_eq,Matrix.one_apply] using v

end Ricci5.AtlasHeat
