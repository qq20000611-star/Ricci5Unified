import Ricci5.KummerIntrinsicStrain

/-! # Controlling the three normal components directly in the C¹ gauge -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

variable {B : MetricField}
private theorem low_symm (c : Low g B F (insertSlice z u)) (i j : Fin 4) :
    axialStrain g z u i j = axialStrain g z u j i := by
  have s (p : Index5) : firstKind g (insertSlice z u) p i.succ j.succ =
      firstKind g (insertSlice z u) p j.succ i.succ := by
    have t : (fun y => g y i.succ j.succ) =ᶠ[𝓝 (insertSlice z u)]
        fun y => g y j.succ i.succ :=
      c.positive.mono fun _ e => real_metric_symm e _ _
    unfold firstKind
    rw [partial_germ_eq t p, add_comm]
  rw [← c.strain_eq,← c.strain_eq]
  simp only [secondForm,s]

private theorem strain_form {g : Space5 → MetricMatrix} {x : Space5} (h : Low g B F x) (u v : Space4) :
    formValue (strain g x) u v = (2*lapse (g x))*formValue (secondForm g x) u v := by
  have hp : Low g B F (insertSlice (x 0) (tailCov x)) := by rwa [recover]
  have he : strain g x = (2*lapse (g x)) • secondForm g x := by
    ext i j
    change axialStrain g (x 0) (tailCov x) i j=2*lapse (g x)*secondForm g x i j
    simpa only [recover] using (hp.strain_eq i j).symm
  rw [he]
  exact (congrArg (fun w : Space4 => u ⬝ᵥ w)
    (Matrix.smul_mulVec (2*lapse (g x)) (secondForm g x : Mat4) v)).trans
    (dotProduct_smul _ u _)

/-- A single quadratic estimate on ∂z h − L_β h controls all three
orthonormal second-form components, with the lower bound for the lapse. -/
theorem Low.control {g : Space5 → MetricMatrix} {x : Space5} (h : Low g B F x)
    {a C N : ℝ} (hN : 0 < N) (hlo : N ≤ lapse (g x))
    (hb : ∀ w ∈ coordinatePlane (0 : Fin 4) 1,
      |a*formValue (strain g x) w w| ≤ C*formValue (tangents (g x)) w w) :
    |a*(second g x).uu| ≤ C/(2*N) ∧ |a*(second g x).vv| ≤ C/(2*N) ∧
    |a*(second g x).uv| ≤ C/(2*N) := by
  have hp : Low g B F (insertSlice (x 0) (tailCov x)) := by rwa [recover]
  obtain ⟨hu,hv,huv⟩ := plane_polarization (tangents_posDef h.pos) (low_symm hp) hb
    (i := 0) (j := 1) (by decide)
  have bound (u v : Space4) (hh : |a*formValue (strain g x) u v| ≤ C) :
      |a*formValue (secondForm g x) u v| ≤ C/(2*N) := by
    rw [strain_form h, mul_left_comm, abs_mul, abs_of_pos (mul_pos (by norm_num) (lapse_pos h.pos))] at hh
    apply (le_div_iff₀ (by positivity : 0 < 2*N)).mpr
    calc
      _ ≤ |a*formValue (secondForm g x) u v| * (2*lapse (g x)) := by gcongr
      _ ≤ C := by rwa [mul_comm]
  exact ⟨bound _ _ hu, bound _ _ hv, bound _ _ huv⟩

end Ricci5.Intrinsic
