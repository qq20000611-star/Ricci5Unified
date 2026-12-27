import Ricci5.KummerA2Jets

/-! # Changing the origin of time without changing parabolic norms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def slabFrom (τ T : ℝ) := {z : Y | z.1 ∈ Icc τ T}
def boxFrom (τ T : ℝ) (z : Y) (h : ℝ) := {y ∈ slabFrom τ T | Near z y h}
def shift (τ : ℝ) (z : Y) : Y := (z.1+τ,z.2)
def clock (τ : ℝ) (F : Field) : Field := F ∘ shift τ
def reset (τ : ℝ) (V : Tower) : Tower := fun w => clock τ (V w)

variable {D D' : Set Y} {τ T a M h : ℝ} {V W : Tower} {k : ℕ} {z y : Y}

@[simp] theorem shift_inv (τ : ℝ) (z : Y) : shift τ (shift (-τ) z) = z := by
  simp [shift]
@[simp] theorem shift_neg_inv (τ : ℝ) (z : Y) : shift (-τ) (shift τ z) = z := by
  simp [shift]
@[simp] theorem reset_inv (τ : ℝ) (V : Tower) : reset τ (reset (-τ) V) = V := by
  funext w z; simp [reset,clock]
@[simp] theorem reset_add (τ : ℝ) (V W : Tower) : reset τ (V+W) = reset τ V+reset τ W := rfl
@[simp] theorem reset_sub (τ : ℝ) (V W : Tower) : reset τ (V-W) = reset τ V-reset τ W := rfl

theorem Near.shifted (j : Near z y h) (τ : ℝ) : Near (shift τ z) (shift τ y) h :=
  ⟨j.space,by simpa only [shift,add_sub_add_right_eq_sub] using j.time⟩

theorem elapsed : MapsTo (fun t => t + -τ) (Icc τ T) (Icc 0 (T-τ)) := by
  intro t e
  simp only [mem_Icc] at e ⊢
  constructor <;> linarith

theorem elapsed_slab : MapsTo (shift (-τ)) (slabFrom τ T) (slab (T-τ)) :=
  fun _ e => elapsed e

theorem elapsed_box : MapsTo (shift (-τ)) (boxFrom τ T z h) (box (T-τ) (shift (-τ) z) h) :=
  fun _ e => ⟨elapsed_slab e.1,e.2.shifted _⟩

theorem Estimate.reset {A : ℕ → ℝ} (e : Estimate D V k a A M)
    (u : MapsTo (shift τ) D' D) : Estimate D' (AxisHeat.reset τ V) k a A M :=
  ⟨fun w j _ x => e.sup w j _ (u x),
    fun w j _ x _ y _ p b => e.top w j (u x) (u y) p (b.shifted τ),
    fun w j _ x _ y _ p b q => e.time w j (u x) (u y) p (b.shifted τ) q⟩

theorem Jets.reset {I J : Set ℝ} (e : Jets J V k)
    (u : MapsTo (fun t => t + τ) I J) : Jets I (AxisHeat.reset τ V) k := by
  refine ⟨fun w j i t x => e.space w j i _ (u x),?_⟩
  intro w j x t p
  have h := (e.time w j x _ (u p)).scomp t
    ((hasDerivAt_id' t).add_const τ).hasDerivWithinAt u
  rw [one_smul] at h
  exact h

end Ricci5.Kummer.AxisHeat
