import Ricci5.KummerBalanceVelocity

/-! # The compensated heat equation follows from the adapted B4 equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g f : Jet (Space X)} {b d : Sharp (Space X)} {dt : Form (Space X)} {A : Square}
  {a : Frame (Space X) Ix} {B M H : Ix → Ix → HeatJet.Jet A}
  {β : Shift X} {τ c : X} {dc : Lin (Space X) X} {u : Space X} {du : Lin (Space X) (Space X)}
  {i j k : Ix}

variable {I : Type*} [Fintype I]
open Parametrix Upgrade
variable {J : Type*} {Q : AtlasHeat.Coeff J} {T α : ℝ} {z : Y} {ξ : I → Field}
  {Z : I → Ix → Field} {w : Ix → Field} {m : Ix → Ix → Field}

open AtlasHeat (ds)
open HeatJet (code ph frame symbol)
variable {P : Pulse X I}

theorem of_operator
    (l : Description T α Q w Z ξ m z)
    (r : Fits P a (P.spatial.sharp b) T Q z Z ξ)
    (s : ∀ i x y, (P.vector i).dd x y = (P.vector i).dd y x)
    (h : g.Metric b) (p : f.Metric d)
    (k : Matrix.of (HeatJet.matrix T Q z m) *
        Matrix.of (chart a (symbol Q z) g dt (P.spatial.sharp b)) = 1)
    (t : ∀ i j, m i j z = co a b i j)
    (e : ∀ i, w i z = a.l i (u-P.clean a f d (P.spatial.sharp b)))
    (j : ∀ i j, ds i (w j) z = a.l j (du (a.e i) -
      P.cleanD a f d (P.spatial.coord g) (P.spatial.sharp b) (a.e i)))
    (o : ∀ x y, P.spatial.operator a 1 f d g b dt
      (P.spatial.twist P.temporal P.motion P.motionD) P.motion P.motionD u du x y = 0) :
    Evolution T Q w Z ξ m z := by
  have n : Adapted a P.spatial P.temporal g b dt (HeatJet.matrix T Q z m)
      (frame T Q z Z ξ) := ⟨r.basis,P.sym s,h,r.counter,k,t⟩
  have v (i j : Ix) : (HeatJet.inverse T Q z m Z ξ i j).v = symbol Q z i j :=
    (l.realize i j).value.symm
  rw [Evolution,r.actual n.sym p e,r.actualD n.sym p j (n.product v).record
    (fun i => (l.realize 0 0).space i)]
  exact n.evolves v (pos_inv (pos_symbol l.frame.elliptic.positive)) p o

end Ricci5.Balance
