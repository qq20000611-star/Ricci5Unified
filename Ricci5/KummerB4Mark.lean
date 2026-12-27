import Ricci5.KummerB4Match
import Ricci5.KummerB4Evaluation

/-! # Recovering the regular source from geometric collar data -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J K M : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {a : Frame X ι} {z : J → Zone}

namespace Mesh
variable {g : Mesh I J} {D : ℝ}
/-- On a marked collar this is the ordinary pullback of the source on the
    regular orbifold. It applies equally in a dilated chart. -/
def Mark (a : Frame X ι) (k : ℝ) (η : Form X) (b : Sharp X) (u : Gauge X)
    (t : Form (Space X)) (v : ChangeField X) (r : Sharp (Space X)) (S : Space X → Space X → ℝ) :=
  ∃ (P : RegularPoint (Space X)) (c : Change (Space X)), P.k = k ∧
    Nonempty (P.Fermi a.axial c (Jet.const (block k η)) (sharpBlock k b)
      (Jet.const (block k η) + v.1) r (t+v.2) u.1 u.2) ∧
      ∀ x y, S x y = P.source a.axial (c.J x) (c.J y)

theorem Mark.eq {k : ℝ} {η : Form X} {b : Sharp X} {u : Gauge X}
    {t : Form (Space X)} {v : ChangeField X} {r : Sharp (Space X)} {S : Space X → Space X → ℝ}
    (h : Mark a k η b u t v r S) (x y : Space X) :
    Base.value a.axial x y (SliceData.flat k η b u) t v r = S x y := by
  obtain ⟨P,c,rfl,⟨e⟩,m⟩ := h
  exact (RegularPoint.Fermi.flat_match a.axial x y η b u t v r e).trans (m x y).symm

def Marked (g : Mesh I J) (a : Frame X ι) (o : Box I X) (L : J → Form (Space X)) :=
  ∀ i, Mark a (o.z.family.k i) (o.z.η i) (o.z.r i) (o.z.gauge i) (o.z.regularRate i)
    (o.v i) (o.rF i) (fun x y => g.read L x y i)

theorem Marked.value {o : Box I X} {L : J → Form (Space X)}
    (m : g.Marked a o L) (x y : Space X) : g.read L x y = o.flat a x y :=
  funext fun i => ((m i).eq x y).symm

def Exterior (a : Frame X ι) (z : J → Zone) (R L : J → Form (Space X)) :=
  ∀ i, (z i).Far → ∃ k η b u t v r,
    Mark a k η b u t v r (fun x y => L i x y) ∧ ∀ x y,
      R i x y = Base.value a.axial x y (SliceData.flat k η b u) t v r

theorem Exterior.matching {R L : J → Form (Space X)} (e : Exterior a z R L)
    (i : J) (h : (z i).Far) : R i = L i := by
  obtain ⟨_,_,_,_,_,_,_,m,p⟩ := e i h
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  exact (p x y).trans (m.eq x y)
end Mesh

end Ricci5.Kummer.Residual
