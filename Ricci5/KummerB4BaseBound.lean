import Ricci5.KummerB4Models

/-! # All scaled coefficients in the shifted linear comparison -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable {z : SliceData I X}
namespace Bounds
variable (h : z.Bounds d m) (p : Small l)
include h
include p
theorem compare {w : I → ℝ} {U V : Points I → Gauge X} {f : Points I → Jet (Space X)}
    {r : Points I → Sharp (Space X)}
    (b : ∀ i, (l*m) i ≤ w i)
    (g : Nearby d w (z.stretched l) f) (v : Nearby d w U V)
    (hz : H d 1 (fun i => sharpBlock (z.k i) (z.r i))) (hr : H d 1 r)
    (dz : ∀ i, DualAt (z.stretched l i).val (sharpBlock (z.k i) (z.r i)))
    (dr : ∀ i, DualAt (f i).val (r i)) :
    Nearby d w (z.base l U) (fun i => ((0,f i,r i,z.k i,0,0,0,V i) : Base X)) := by
  have e (i : I) : (l^2*m) i ≤ w i :=
    (mul_le_mul_of_nonneg_right (p.sq i) (h.nonneg i)).trans (b i)
  have a := p.square.mul h.small
  have n := (Nearby.toZero (h.force.atScale p.square.nonneg) a.le).mono e
  have c := (Nearby.toZero (h.vector.atScale p.square.nonneg) a.le).mono e
  have dc := (Nearby.toZero (h.vertical.atScale p.square.nonneg) a.le).mono e
  have s := (Nearby.toZero (h.shifted p) (p.mul h.small).le).mono b
  have k := Nearby.refl h.lapse g.dist.nonneg
  have j := g.fst.inverse hz hr dz dr
  exact s.pair (g.pair (j.pair (k.pair (n.pair (c.pair (dc.pair v))))))

theorem time_close {w : I → ℝ} {kt : Points I → ℝ}
    (b : ∀ i, (l*m) i ≤ w i) (a : H d 1 kt) :
    Nearby d w (z.rate l kt) (fun i => block (kt i) 0) := by
  have n := (Nearby.toZero (h.time.atScale p.square.nonneg) (p.square.mul h.small).le).mono
    (u:=w) fun i => (mul_le_mul_of_nonneg_right (p.sq i) (h.nonneg i)).trans (b i)
  exact ((Nearby.refl a n.dist.nonneg).pair n).map (P:=fun v => block v.1 v.2) (by fun_prop)
end Bounds

end SliceData

end Ricci5.Kummer.Residual
