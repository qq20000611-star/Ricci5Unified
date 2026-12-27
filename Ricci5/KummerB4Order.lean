import Ricci5.KummerB4MotionMap
import Ricci5.KummerB4TestField

/-! # Weighted material estimates, including the mixed first derivative product -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {J U I : Type*} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {g : Mesh I (J × U)} {W Z : Scale → ℝ}
    {A : Field J U (Lin E F)} {f : Field J U E}
structure Order (g : Mesh I (J × U)) (W : Scale → ℝ) (f : Field J U E) : Prop where
  val : g.Bound W (observe f.val)
  time : g.Bound (fun p => W p/p.L^2) (observe f.time)
  axial : g.Bound (fun p => W p/p.L) (observe f.axial)
  square : g.Bound (fun p => W p/p.L^2) (observe f.square)

theorem Order.linear (L : Lin E F) (a : Order g W f) : Order g W (f.linear L) :=
  ⟨H.linear a.val L,H.linear a.time L,H.linear a.axial L,H.linear a.square L⟩

theorem Order.apply (a : Order g W A) (b : Order g Z f) :
    Order g (W*Z) (A.apply f) := by
  have l (i : I) (t : ℝ) : W (g.p i) / t * Z (g.p i) ≤ (W*Z) (g.p i) / t :=
    (div_mul_eq_mul_div _ _ _).le
  have r (i : I) (t : ℝ) : W (g.p i) * (Z (g.p i) / t) ≤ (W*Z) (g.p i) / t :=
    (mul_div_assoc _ _ _).symm.le
  have e : H g.d ((fun p => (W*Z) p/p.L^2) ∘ g.p)
      (fun i => observe A.axial (g.point i) (observe f.axial (g.point i))) :=
    (H.eval a.axial b.axial).mono fun i => by
      simp only [Pi.mul_apply,Function.comp_apply,div_mul_div_comm,pow_two]
      exact le_rfl
  exact ⟨H.eval a.val b.val,
    ((H.eval a.time b.val).mono (fun i => l i _)).add
      ((H.eval a.val b.time).mono (fun i => r i _)),
    ((H.eval a.axial b.val).mono (fun i => l i _)).add
      ((H.eval a.val b.axial).mono (fun i => r i _)),
    (((H.eval a.square b.val).mono (fun i => l i _)).add e).add
      (e.add ((H.eval a.val b.square).mono (fun i => r i _)))⟩
end Testing

end Ricci5.Kummer.Residual
