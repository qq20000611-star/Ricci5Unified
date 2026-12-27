import Ricci5.KummerA2CoverStability

/-! # One selected axis or all inversion axes with the original periods -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace Cover

/-- A single orbit of the central axis, without a choice of fundamental cell. -/
def single (Γ : AddSubgroup E) (D r : ℝ) (h : 1 ≤ D)
    (b : ∀ x : E, ∃ v ∈ Γ, ‖x-v‖ ≤ D) (p : 0 < r)
    (s : ∀ v ∈ Γ, normalPart v ≠ 0 → 2*r ≤ ‖normalPart v‖) : Cover :=
  ⟨Γ,D,h,b,Γ,le_rfl,fun _ u => Or.inl u,r,p,s⟩

variable (L : Cover)

def fixedLifts : AddSubgroup E where
  carrier := {x | x - reflect x ∈ L.Λ}
  zero_mem' := by simp [←reflection_apply]
  add_mem' := by
    intro x y h k
    change x + y - reflect (x + y) ∈ L.Λ
    rw [←reflection_apply,map_add,reflection_apply,reflection_apply,
      add_sub_add_comm]
    exact L.Λ.add_mem h k
  neg_mem' := by
    intro x h
    change -x - reflect (-x) ∈ L.Λ
    rw [←reflection_apply,map_neg,reflection_apply,neg_sub_neg,←neg_sub]
    exact L.Λ.neg_mem h

theorem marked_separation (x : E) (h : x ∈ L.fixedLifts) (e : normalPart x ≠ 0) :
    2 * (L.ι/2) ≤ ‖normalPart x‖ := by
  have q : normalPart (x - reflect x) = (2:ℝ) • normalPart x := by
    rw [normal_sub,normal_invert,sub_neg_eq_add,two_smul]
  have n : normalPart (x - reflect x) ≠ 0 := by rw [q]; exact smul_ne_zero two_ne_zero e
  have d := L.separated _ (L.contains h) n
  rw [q,norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two] at d
  linarith

/-- The radius sees the entire singular locus. The fields continue to
    live on precisely the same torus. -/
def allAxes (h : L.Stable) : Cover where
  Λ := L.Λ
  R := L.R
  size := L.size
  bounded := L.bounded
  marks := L.fixedLifts
  contains := fun x e => L.Λ.sub_mem e (h x e)
  fixed := fun _ e => Or.inr e
  ι := L.ι/2
  injective := half_pos L.injective
  separated := L.marked_separation

@[simp] theorem allAxes_periods (h : L.Stable) : (L.allAxes h).Λ = L.Λ := rfl

theorem allAxes_stable (h : L.Stable) : (L.allAxes h).Stable := h

theorem fixed_iff (h : L.Stable) (x : E) :
    (L.allAxes h).radius.ρ x = 0 ↔ x - reflect x ∈ L.Λ := by
  rw [zero_iff]
  constructor
  · rintro ⟨v,hv,u,rfl⟩
    rw [←reflection_apply,map_add,reflection_apply,reflection_apply,reflect_axis,
      add_sub_add_left_eq_sub]
    exact hv
  intro e
  exact ⟨x,e,0,by rw [axis_zero,zero_add]⟩

theorem chart_at_mark {v : E} (h : v ∈ L.marks) {x : E} (p : ‖normalPart x‖ ≤ L.ι) :
    L.radius.ρ (x+v) = ‖normalPart x‖ := (L.by_mark h x).trans (L.chart x p)

end Cover

end Ricci5.Kummer.AxisHeat
