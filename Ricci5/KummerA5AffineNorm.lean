import Ricci5.KummerA5AffineBox

/-! # Exact transport of supremum, parabolic and fixed-space time increments -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Coordinates

variable {u : Point} {E : Set Point} {α q r M d : ℝ} {f : Fn}

def unitField (u : Point) (r d : ℝ) (f : Fn) : Fn := fun v => r^d * scaled u r f v

theorem convert (i : 0 < r) {x h : ℝ} (a : 0 < h) :
    |r^d * x| ≤ M*r^q*h^α ↔ |x| ≤ M*r^(q-d-α)*(r*h)^α := by
  have e : r^d * (M*r^(q-d-α)*(r*h)^α) = M*r^q*h^α := by
    rw [Real.mul_rpow i.le a.le,
      show r^d * (M*r^(q-d-α)*(r^α*h^α)) = M * (r^d*(r^(q-d-α)*r^α))*h^α by ring,
      ←Real.rpow_add i,sub_add_cancel,←Real.rpow_add i,add_sub_cancel]
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos i _),←e,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos i d)]

theorem bdd (i : 0 < r) :
    Bdd (boxMap u r '' E) f (M*r^(q-d)) ↔ Bdd E (unitField u r d f) (M*r^q) := by
  have h (v) : |unitField u r d f v| ≤ M*r^q ↔ |f (boxMap u r v)| ≤ M*r^(q-d) := by
    simpa only [unitField,scaled,Function.comp_apply,Real.rpow_zero,mul_one,sub_zero]
      using (convert (x:=f (boxMap u r v)) (M:=M) (q:=q) (α:=0) (d:=d) i zero_lt_one)
  exact ⟨fun a v k => (h v).mpr (a _ (mem_image_of_mem _ k)),
    fun a _ ⟨v,k,y⟩ => y ▸ (h v).mp (a v k)⟩

theorem osc (i : 0 < r) :
    Osc (boxMap u r '' E) f α (M*r^(q-d-α)) ↔ Osc E (unitField u r d f) α (M*r^q) := by
  constructor
  · intro a x b y c h j l
    simp only [unitField,scaled,Function.comp_apply,←mul_sub,convert i j]
    exact a (mem_image_of_mem _ b) (mem_image_of_mem _ c) (mul_pos i j)
      ((boxMap_dist _ _ _ i).trans_le (mul_le_mul_of_nonneg_left l i.le))
  rintro a _ ⟨x,b,rfl⟩ _ ⟨y,c,rfl⟩ h j l
  have e : distP x y ≤ h/r := by
    rw [le_div_iff₀ i,mul_comm,←boxMap_dist u _ _ i]; exact l
  have k := a b c (div_pos j i) e
  simp only [unitField,scaled,Function.comp_apply,←mul_sub,convert i (div_pos j i),
    mul_div_cancel₀ _ i.ne'] at k
  exact k

theorem time (i : 0 < r) :
    Tick (boxMap u r '' E) f α (M*r^(q-d-(1+α))) ↔ Tick E (unitField u r d f) α (M*r^q) := by
  constructor
  · intro a x b y c h j l w
    simp only [unitField,scaled,Function.comp_apply,←mul_sub,convert i j]
    apply a (mem_image_of_mem _ b) (mem_image_of_mem _ c) (mul_pos i j)
    · rw [boxMap_dt,abs_mul,abs_of_nonneg (sq_nonneg r),mul_pow]
      exact mul_le_mul_of_nonneg_left l (sq_nonneg _)
    simp [boxMap,w]
  rintro a _ ⟨x,b,rfl⟩ _ ⟨y,c,rfl⟩ h j l w
  rw [boxMap_dt,abs_mul,abs_of_nonneg (sq_nonneg r)] at l
  have v : |y.1-x.1| ≤ (h/r)^2 := by rw [div_pow,le_div_iff₀ (by positivity),mul_comm]; exact l
  have o := sub_eq_zero.mpr w
  rw [boxMap_dx,mul_eq_zero] at o
  have k := a b c (div_pos j i) v (sub_eq_zero.mp (o.resolve_left i.ne'))
  simp only [unitField,scaled,Function.comp_apply,←mul_sub,convert i (div_pos j i),
    mul_div_cancel₀ _ i.ne'] at k
  exact k

end Coordinates

end Ricci5.Kummer.Terminal
