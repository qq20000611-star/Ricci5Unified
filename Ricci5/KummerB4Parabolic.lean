import Ricci5.KummerB4Insert
import Ricci5.KummerB4CovScale
import Ricci5.KummerB4TimeScale
import Ricci5.KummerB4Interior

/-! # Converting scaled operator evaluations back to physical size -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

def Drift.dilate (z : Drift X) (s : ℝ) : Drift X :=
  (s^2 • z.1,s • z.2.1,s^2 • z.2.2.1,s • z.2.2.2.1,s^2 • z.2.2.2.2)

def Base.dilate (p : Base X) (s : ℝ) : Base X :=
  (p.shift.dilate s,p.metric.dilate s,p.sharp,p.speed,p.drift.dilate s)

def ChangeField.dilate (h : ChangeField X) (s : ℝ) : ChangeField X :=
  (h.1.dilate s,s^2 • h.2)

variable (s : ℝ)
omit [FiniteDimensional ℝ X] in
theorem ChangeField.dilate_add (h v : ChangeField X) :
    (h+v).dilate s = h.dilate s + v.dilate s := by
  simp [dilate,Jet.dilate_add,smul_add,Prod.mk_add_mk]

theorem Jet.dilate_product (g : Jet X) (k : ℝ) :
    (g.product k).dilate s = (g.dilate s).product k := by
  apply jet_ext
  · intro x y; rfl
  · intro x y z; simp only [dilate_d,product_d,smul_apply]
  · intro t x y z; simp only [dilate_dd,product_dd,smul_apply]

theorem dilate_interior (a : Frame X ι) (g : Jet X) (r : Sharp X) (k : ℝ)
    (h : Jet (Space X)) (dt : Form (Space X)) (x y : Space X) :
    interior a (g.dilate s) r k (h.dilate s) (s^2 • dt) x y =
    s^2 * interior a g r k h dt x y := by
  rw [interior,interior,←Jet.dilate_product,dilate_lich]
  simp only [smul_apply,smul_eq_mul]; ring

theorem Base.dilate_value (a : Frame (Space X) ι) (x y : Space X) (p : Base X)
    (t : Form (Space X)) (v : ChangeField X) (r : Sharp (Space X)) :
    value a x y (p.dilate s) (s^2 • t) (v.dilate s) r = s^2 * value a x y p t v r := by
  change (p.shift.dilate s).operator a p.speed (p.metric.dilate s) p.sharp
    (p.metric.dilate s + v.1.dilate s) r (s^2 • t + s^2 • v.2) _ _ _ _ _ x y = _
  rw [←Jet.dilate_add,←smul_add]
  exact p.shift.dilate_operator s _ _ _ _ _ _ _ _ _ _ _ _ x y

end Ricci5.Kummer.Residual
