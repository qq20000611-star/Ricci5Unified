import Ricci5.KummerB4Degrees
import Ricci5.KummerB4Stability
import Ricci5.KummerB4NearbyPair

/-! # Metric parameters inherit a perturbation without a loss of weight -/
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

namespace Base
variable (a : Frame (Space X) ι) (x y : Space X) (p : Base X)
variable {P Q : Points I → Base X} {v z : Points I → ChangeField X}
    {r s : Points I → Sharp (Space X)} {t t' : Points I → Form (Space X)}

structure Accept (P : Points I → Base X) (v : Points I → ChangeField X)
    (r : Points I → Sharp (Space X)) (d : Grid I) : Prop where
  base : H d 1 P
  inv : H d 1 r
  valid : ∀ i, (P i).Valid
  sym : ∀ i, (v i).1.Sym
  pos : ∀ i, ((P i).metric+(v i).1).Metric (r i)

theorem param_close (c : Nearby d u P Q) (e : Nearby d u v z)
    (j : Accept P v r d) (l : Accept Q z s d) :
    Nearby d u (fun i => (P i).parameters (v i).1 (r i))
      (fun i => (Q i).parameters (z i).1 (s i)) := by
  have m : Nearby d u (fun i => ((P i).metric + (v i).1).val)
      (fun i => ((Q i).metric + (z i).1).val) := (c.snd.fst.add e.fst).fst
  exact c.pair (m.pair (m.inverse j.inv l.inv (fun i => (j.pos i).dualAt)
    (fun i => (l.pos i).dualAt)))

theorem param_bound (h : H d 1 v) (j : Accept P v r d) :
    H d 1 (fun i => (P i).parameters (v i).1 (r i)) :=
  j.base.pair (((j.base.snd.fst.add h.fst).fst).pair j.inv)

theorem Accept.formula (j : Accept P v r d) (i : Points I) (t : Form (Space X)) :
    value a x y (P i) t (v i) (r i) =
      baseline a x y (P i) t + action a x y (P i) (v i) +
        second a x y (P i) (v i).1 (r i) :=
  insertion a x y (P i) (j.valid i) t (v i) (j.sym i) (j.pos i)

end Base

end Ricci5.Kummer.Residual
