import Ricci5.KummerB4RegularPoint

/-! # Exterior identity in the actual convention for the unshifted frame -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

variable {ι : Type*} [Fintype ι]
variable (a : Frame (Space X) ι) (x y : Space X) (k : ℝ) (η : Form X) (b : Sharp X)
    (u : Gauge X) (t : Form (Space X)) (v : ChangeField X) (r : Sharp (Space X))

theorem Shift.zero_insert : (0 : Shift X).insert u.1 u.2 = ⇑u.2 := by
  funext x
  simp [insert_apply,J,β,d,transport_apply]

theorem SliceData.flat_value :
    Base.value a x y (flat k η b u) t v r =
      residual a k (Jet.const (block k η)) (sharpBlock k b)
        (Jet.const (block k η) + v.1) r (t+v.2) u.1 u.2 x y := by
  simp only [Base.value,Base.evaluate,flat,Base.shift,Base.metric,Base.speed,
    Base.sharp,Base.drift,Shift.operator,Shift.zero_split,Shift.zero_insert,residual]
  simp [Shift.evolution,Shift.transportRate]

theorem RegularPoint.Fermi.flat_match {P : RegularPoint (Space X)} {c : Change (Space X)}
    (e : P.Fermi a c (Jet.const (block P.k η)) (sharpBlock P.k b)
      (Jet.const (block P.k η) + v.1) r (t+v.2) u.1 u.2) :
    Base.value a x y (SliceData.flat P.k η b u) t v r =
      P.source a (c.J x) (c.J y) := by
  rw [SliceData.flat_value]
  exact e.match_source x y

end Ricci5.Kummer.Residual
