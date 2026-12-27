import Ricci5.KummerB4StripTensor
import Ricci5.KummerB4ObserveWeak
import Ricci5.KummerB4Normalized

/-! # Local realization of the residual at an evaluation site in material coordinates -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} [Fintype ι]

/-- A site may use any of the charts containing it. The material path
    is recorded locally along with its original first-order raw fields. -/
structure Site (X P : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  Ω : Set (Chart (Space X))
  B : Chart (Space X) → Coefficient X P
  r : Chart (Space X) → Raw (Space X)
  k : Path P
  chart : Strip Ω B r
  atPoint : Chart (Space X)
  inside : atPoint ∈ Ω

namespace Site
variable (d : Site X P) (a : Frame X ι)

def residual := result d.B d.r a.axial d.k d.atPoint
def J := ((d.B d.atPoint).shift (d.k.ordinary d.atPoint) 0).J

/-- Compatibility with the two insertions, without using a raw derivative
    of the axial shift in time. -/
def Reads (h : Physical X) :=
  let p := d.atPoint
  (d.r p).g = (d.r p).back + h.inserted.1 ∧ (d.r p).dt = h.rate + h.inserted.2 ∧
    h.base = (d.B p).background (d.k.ordinary p) (d.r p) ∧ h.inverse = (d.r p).b

theorem combined {h : Physical X} (l : d.Reads h) (x y : Space X) :
    d.residual a x y = h.combined a x y := by
  let z := d.atPoint
  have eq : (d.B z).entry (d.k.ordinary z) (d.r z) h.rate h.inserted h.fiber h.sharp h.w = h := by
    rw [Coefficient.entry,←l.2.2.1,←l.2.2.2]
  have e := (d.B z).physical_value (d.k.ordinary z) (d.r z) h.rate h.inserted h.fiber
    h.sharp h.w a l.1 l.2.1 x y
  rw [Coefficient.agrees,eq] at e
  unfold residual result
  rw [Coefficient.splitForm_apply]
  exact e

theorem normalized {I : Type*} {o : Box I X} {u : Points I} {s : ℝ}
    {h : Physical X} (l : d.Reads h) (b : h.Scaled s o u) (x y : Space X) :
    o.val a x y u = s^2 * d.residual a x y := by
  rw [d.combined a l]
  exact b.combined a x y

end Site

end Weak

end Ricci5.Kummer.Residual
