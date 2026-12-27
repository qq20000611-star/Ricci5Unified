import Ricci5.KummerA1ZoomJet

/-! # The original rescaled norm including both parabolic seminorms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Smooth.zoom_diff [OpenD D] (f : Smooth D F) (g : Good D z)
    (u : x ∈ modelBox) (v : y ∈ modelBox) (m : 0 < h)
    (e : |jet F w (zoom z y) - jet F w (zoom z x)| ≤
      c * rad z^(q-degree w-p) * (rad z*h)^p) :
    |jet (F ∘ zoom z) w y - jet (F ∘ zoom z) w x| ≤ c*rad z^q*h^p := by
  rw [f.on_model g v,f.on_model g u,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg g.pos.le _)]
  exact (mul_le_mul_of_nonneg_left e (pow_nonneg g.pos.le _)).trans_eq
    (zoom_diff_weight g.pos m _ _ _ _)

theorem Smooth.zoom_whole [OpenD D] (f : Smooth D F) (g : Good D z)
    (b : Scaled (back z) (jet F) k a q (rad z) c) :
    Whole modelBox (jet (F ∘ zoom z)) k a (c*rad z^q) := by
  constructor
  · intro w e y v
    rw [f.on_model g v,abs_mul,abs_of_nonneg (pow_nonneg g.pos.le _)]
    exact (mul_le_mul_of_nonneg_left (b.sup w e _ (zoom_mem z v))
      (pow_nonneg g.pos.le _)).trans_eq (zoom_weight g.pos _ _ _)
  · intro w e x u y v h m l
    apply f.zoom_diff g u v m
    rw [e]
    exact b.top w e (zoom_mem z u) (zoom_mem z v) (mul_pos g.pos m) (zoom_near z l)
  intro w e x u y v h m l j
  apply f.zoom_diff g u v m
  have t : q-degree w-(1+a) = q-k-a := by rw [←e,Nat.cast_add,Nat.cast_one]; ring
  rw [t]
  exact b.time w e (zoom_mem z u) (zoom_mem z v) (mul_pos g.pos m) (zoom_near z l)
    (by rw [zoom_space,zoom_space,j])

def NormOnBoxes (D : Set Y) (a : ℝ) (k : ℕ) (q : ℝ) (A : Y → Scalar) :=
  ∃ C, 0 < C ∧ ∀ z, Good D z → Whole modelBox (jet (A z ∘ zoom z)) k a (C*rad z^q)

abbrev Rescaled (D : Set Y) (a : ℝ) (k : ℕ) (q : ℝ) (F : Scalar) :=
  NormOnBoxes D a k q (fun _ => F)

theorem Boxes.rescale [OpenD D] {A : Y → Scalar} (h : Boxes D a k q A)
    (f : ∀ z, Smooth D (A z)) : NormOnBoxes D a k q A := by
  obtain ⟨C,c,m⟩ := h
  exact ⟨C,c,fun _ g => (f _).zoom_whole g (m _ g)⟩

theorem Loc1.rescale [OpenD D] (h : Loc1 D a q F) : Rescaled D a 1 q F :=
  h.norm.rescale (fun _ => h.smooth)

end Ricci5.Kummer.AxisChart
