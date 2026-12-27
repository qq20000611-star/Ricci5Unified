import Ricci5.EguchiHansonQuaternionRows
import Ricci5.EguchiHansonRotatedModes

/-! Simultaneous classification of the three form components of a
trace-free field with the stated closure and endpoint regularity.
The surviving fields are exactly the frame modes used in the shell
projection. No stationary kernel classification is an input. -/
noncomputable section
open Set
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open PeriodForm Ricci5.PeriodMoments.QuaternionFrame

abbrev Coeff := ℝ × Angle → ℍ

structure RegularPair (a : ℝ) (q : Coeff) (u b : Family) : Prop where
  cylinder : Cylinder u b
  traces : Traces b
  imag : ∀ x∈inside, (q x).re=0
  components : ∀ x∈inside,
    let ω := quaternionForm a (point a x.1 x.2) (q x)
    (fun i => u x.1 i x.2)=rpull (speed a x.1) ω ∧ (fun i => b x.1 i x.2)=apull ω

variable {a : ℝ} {q : Coeff} {u b : Family}

theorem RegularPair.frame_form (h : RegularPair a q u b) : FrameForm a u b := by
  intro x hx
  have v := h.components x hx
  dsimp only at v
  rw [quaternionForm_eq _ _ (h.imag _ hx)] at v
  exact ⟨_,_,_,v⟩

theorem RegularPair.value (h : RegularPair a q u b) (ha : 0<a)
    {x : ℝ × Angle} (hx : x∈inside) :
    q x=coefficient a b • periodQuaternion a (radial a x.1) := by
  have hs : x.1∈Ioo (0:ℝ) 1 := hx.1
  have pos : 0<x.1 := hs.1
  have hp : 0<1-x.1^2 := by nlinarith [hs.2]
  have hv : 0<speed a x.1 := by unfold speed; positivity
  have m := point_chart ha hx
  apply radial_injective ha m hv (h.imag _ hx)
  · simp [periodQuaternion,frame]
  · have e := classify_at ha h.cylinder h.traces h.frame_form hx
    exact (h.components _ hx).1.symm.trans
      (e.1.trans (radial_model a ha m (speed a x.1) (coefficient a b)).symm)

theorem rotated_smul (ψ c : ℝ) (q : ℍ) (j : Fin 3) :
    rotatedMode ψ (c • q) j=c • rotatedMode ψ q j := by
  fin_cases j <;> simp [rotatedMode,mode_smul,smul_sub,smul_add,smul_comm c]

/-- The common coefficients work at every point in the fixed and
rotating frames. The angle can be any specified function of the point. -/
theorem three_modes (ha : 0<a) {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}
    (h : ∀ j, RegularPair a (Q j) (U j) (B j)) (ψ : ℝ × Angle → ℝ) :
    ∃ c : Fin 3 → ℝ, (∀ j, c j=period (B j)/(Real.pi*a^2)) ∧
      ∀ x∈inside,
        (∑ j, mode j (Q j x))=(∑ j, c j • mode j (periodQuaternion a (radial a x.1))) ∧
        (∑ j, rotatedMode (ψ x) (Q j x) j)=
          (∑ j, c j • rotatedMode (ψ x) (periodQuaternion a (radial a x.1)) j) := by
  refine ⟨fun j => coefficient a (B j),fun _ => rfl,?_⟩
  intro x hx
  constructor
  · exact Finset.sum_congr rfl fun j _ => by rw [(h j).value ha hx,mode_smul]
  · exact Finset.sum_congr rfl fun j _ => by rw [(h j).value ha hx,rotated_smul]

end Ricci5.EguchiHanson.Link
