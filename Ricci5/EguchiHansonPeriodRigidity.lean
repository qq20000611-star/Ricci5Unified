import Ricci5.EguchiHansonPeriodIdentification
import Ricci5.EguchiHansonLinkLinearity

/-! Uniqueness in the duality summand with regular compactified traces.
The coefficient is determined by a single period on the exceptional sphere. -/
noncomputable section
open Set
namespace Ricci5.EguchiHanson.Link
open PeriodForm

variable {a : ℝ} {u b : Family}

def coefficient (a : ℝ) (b : Family) := period b/(Real.pi*a^2)

theorem classify (ha : 0<a) (h : Cylinder u b) (e : Traces b) (m : FrameForm a u b) :
    ∀ s∈unitSegment, ∀ x∈box, ∀ i,
      u s i x=coefficient a b*refU a s i x ∧ b s i x=coefficient a b*refB a s i x := by
  let c := coefficient a b
  have f := ref_cylinder a
  have w := h.lin f c
  have trace := e.lin (ref_traces a) c
  have dual : Duality a (remove u (refU a) c) (remove b (refB a) c) :=
    fun x hx => (m.duality x hx).lin ((ref_frame ha).duality x hx) c
  have zero : period (remove b (refB a) c)=0 := by
    rw [period_lin h.tangent f.tangent,ref_period]
    unfold c coefficient
    rw [div_mul_cancel₀ _ (by positivity),sub_self]
  intro s hs x hx i
  obtain ⟨ru,rb⟩ := w.rigid trace (dual.definite ha) zero s hs x hx i
  exact ⟨sub_eq_zero.mp ru,sub_eq_zero.mp rb⟩

theorem classify_at (ha : 0<a) (h : Cylinder u b) (e : Traces b) (m : FrameForm a u b)
    {x : ℝ × Angle} (hx : x∈inside) :
    let ω := exteriorDerivative a (point a x.1 x.2)
    (fun i => u x.1 i x.2)=coefficient a b • rpull (speed a x.1) ω ∧
    (fun i => b x.1 i x.2)=coefficient a b • apull ω := by
  have r := ref_identification ha x hx
  dsimp only at r ⊢
  rw [←r.1,←r.2]
  have h' := inside_strip hx
  have v := classify ha h e m x.1 h'.1 x.2 h'.2
  exact ⟨funext fun i => (v i).1,funext fun i => (v i).2⟩

end Ricci5.EguchiHanson.Link
