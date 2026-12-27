import Ricci5.KummerLoopTests

/-! # Coordinate tests, simultaneous systems and affine combinations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Loop

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  {K : Set X} {P Q : K → K → Prop} {f g : K → ℝ}

omit [TopologicalSpace X] in
theorem Blends.const (a : ℝ) : Blends (K:=K) (fun _ => a) := by
  intro y z w s t _ _ l _
  rw [←add_mul,l,one_mul]

omit [TopologicalSpace X] in
theorem Blends.sub (h : Blends f) (k : Blends g) : Blends (fun x => f x - g x) := by
  intro y z w a b i j l d
  dsimp only
  rw [h y z w a b i j l d,k y z w a b i j l d]
  ring

theorem Detects.and (p : Detects P) (q : Detects Q) : Detects (fun x y => P x y ∧ Q x y) := by
  intro x h
  rcases not_and_or.mp h with a|a
  · obtain ⟨r,b,c⟩ := p x a
    exact ⟨r,b,fun _ _ s => c _ _ s.1⟩
  obtain ⟨r,b,c⟩ := q x a
  exact ⟨r,b,fun _ _ s => c _ _ s.2⟩

theorem Detects.all {I : Sort*} {R : K → K → I → Prop}
    (h : ∀ i, Detects (fun x y => R x y i)) :
    Detects (fun x y => ∀ i, R x y i) := by
  intro x k
  obtain ⟨i,a⟩ := not_forall.mp k
  obtain ⟨r,b,c⟩ := h i x a
  exact ⟨r,b,fun _ _ s => c _ _ (s i)⟩

theorem tests {A B : K → K → ℝ}
    (f : ∀ y, Continuous (fun x => A x y)) (g : ∀ y, Continuous (fun x => B x y))
    (h : Continuous (fun x => A x x)) (k : Continuous (fun x => B x x))
    (p : ∀ x, Blends (A x)) (q : ∀ x, Blends (B x)) :
    Detects (fun x y => A x y = B x y) := by
  intro x m
  rcases lt_or_gt_of_ne m with a|a
  · exact ⟨⟨fun v w => B v w - A v w,fun w => (g w).sub (f w),k.sub h,fun v => (q v).sub (p v)⟩,
      sub_pos.mpr a,fun _ _ l => sub_eq_zero.mpr l.symm⟩
  exact ⟨⟨fun v w => A v w - B v w,fun w => (f w).sub (g w),h.sub k,fun v => (p v).sub (q v)⟩,
      sub_pos.mpr a,fun _ _ l => sub_eq_zero.mpr l⟩

theorem graph (a : Continuous f) (b : Continuous g) (l : Blends g) :
    Detects (fun x y => f x = g y) :=
  tests (fun _ => a) (fun _ => continuous_const) a b (fun x => Blends.const (f x)) (fun _ => l)

end Ricci5.Loop
