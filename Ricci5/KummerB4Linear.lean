import Ricci5.KummerB4Quasilinear
import Ricci5.KummerB4Lower

/-! # Separation of the Hessian and the quadratic gradient term -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (a : Frame V ι) {g : Jet V} {r : Sharp V} (T : Tri V ℝ) (H : Quad V ℝ)

def linearSlot (H : Quad V ℝ) (x y e u : V) :=
  2 * (koszul (H e) x y u - koszul (H x) e y u) -
    (koszul (H x) e u y + koszul (H y) e u x)

def rawLinear (r : Sharp V) (x y : V) :=
  ∑ i, linearSlot H x y (a.e i) (r (a.l i))

def principal (r : Sharp V) (x y : V) :=
  (rawLinear a H r x y + rawLinear a H r y x) / 2

def quadratic (M : Form V) (r : Sharp V) (x y : V) :=
  (terms a M r T 0 x y + terms a M r T 0 y x) / 2

lemma changeD_split (r : Sharp V) (t x y : V) :
    changeD r T H t x y = changeD r T 0 t x y + r (koszul (H t) x y) := by
  have h : koszul (0 : Tri V ℝ) x y = 0 := by
    ext z; simp [koszul_apply]
  rw [changeD_apply,changeD_apply,zero_apply,h]
  simp; abel

lemma vectorCov_split (r : Sharp V) (t : V) :
    vectorCov a r T H t =
      vectorCov a r T 0 t + ∑ i, r (koszul (H t) (a.e i) (r (a.l i))) := by
  simp only [vectorCov,Frame.trace,changeD_split T H,Finset.sum_add_distrib]
  abel

lemma terms_split (m : g.Metric r) (x y : V) :
    terms a g.val r T H x y = terms a g.val r T 0 x y + rawLinear a H r x y := by
  rw [terms,terms,vectorCov_split a T H r x,vectorCov_split a T H r y,m.base x _,m.base x _]
  have e (l : Dual V) (u : Dual V) : l (r u) = u (r l) := m.dual _ _
  simp only [Frame.tr,curve_apply,changeD_split T H,map_sum,sum_apply,
    map_add,map_sub,add_apply,m.right,e (a.l _),Finset.sum_add_distrib,
    Finset.sum_sub_distrib,rawLinear,linearSlot,←Finset.mul_sum]
  ring

theorem modified_sym (m : g.Metric r) (f : Jet V) (b : Sharp V) (x y : V) :
    modified a f b g r x y = modified a f b g r y x := by
  rw [modified,modified,m.ricci_sym a x y]
  simp only [lie,m.first,m.base]
  ring

end Ricci5.Kummer.Residual
