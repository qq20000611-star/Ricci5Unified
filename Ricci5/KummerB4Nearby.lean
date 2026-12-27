import Ricci5.KummerB4BoundedBilinear

/-! # Two bounded fields separated by a prescribed Hölder scale -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    [NormedAddCommGroup G]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

structure Nearby (d : Grid I) (w : I → ℝ) (f g : Points I → E) : Prop where
  left : H d 1 f
  right : H d 1 g
  dist : H d w (fun x => f x - g x)

namespace Nearby
theorem refl (h : H d 1 f) (hw : ∀ i, 0 ≤ w i) : Nearby d w f f :=
  ⟨h,h,(H.zero (E:=E) d hw).congr fun _ => (sub_self _).symm⟩

theorem toZero (h : H d w f) {C : ℝ} (e : ∀ i, w i ≤ C) :
    Nearby d w f (fun _ => 0) :=
  ⟨h.bounded e,H.const _ _,h.congr (fun _ => (sub_zero _).symm)⟩

variable (p : Nearby d w f g)
include p

theorem symm : Nearby d w g f :=
  ⟨p.right,p.left,p.dist.neg.congr fun _ => neg_sub _ _⟩
theorem pair {k : Points I → F} (q : Nearby d w l k) :
    Nearby d w (fun x => (f x,l x)) (fun x => (g x,k x)) :=
  ⟨p.left.pair q.left,p.right.pair q.right,p.dist.pair q.dist⟩

theorem mono (e : ∀ i, w i ≤ u i) : Nearby d u f g :=
  ⟨p.left,p.right,p.dist.mono e⟩

theorem chain {k : Points I → E} (q : Nearby d w g k) : Nearby d w f k :=
  ⟨p.left,q.right,(p.dist.add q.dist).congr fun _ => sub_add_sub_cancel _ _ _⟩

theorem map [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {P : E → F} (a : ContDiff ℝ 2 P) :
    Nearby d w (fun x => P (f x)) (fun x => P (g x)) :=
  ⟨p.left.smooth (a.of_le (by norm_num)),p.right.smooth (a.of_le (by norm_num)),
    p.left.smooth_diff p.right p.dist a⟩

end Nearby

end Ricci5.Kummer.Residual
