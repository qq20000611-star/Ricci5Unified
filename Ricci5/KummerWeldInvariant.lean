import Ricci5.KummerWeldJacobian

/-! # Scalar heat operators commute with stationary changes of covariant data -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp Frame up Shift Change Dual christ)
open Canvas (Room frame)
open Channel (Law)
open AtlasHeat Parametrix
open HeatJet (Row)
variable {T α : ℝ} {G N : State} {a b : Law} {z w : Y} {c : Change Room}
    {φ ψ : Ix → Field} {i j : Ix}

open Matrix
open HeatChange (moveTo)
open Bochner (evaluateAt mat jacobian)

theorem invertible (c : Change Room) : Bochner.invertible (State.jac c) := by
  let p (x : Row) : Room := ∑ j, x j • frame.e j
  have l (i : Ix) (x : Row) : frame.l i (p x) = x i := by
    have j (k : Ix) := Epoch.axial.basis i k
    simp [p,j]
  have d (x : Row) : mat (State.jac c) *ᵥ x = Balance.components frame (c.J (p x)) := by
    funext j
    simp only [Matrix.mulVec,dotProduct,Bochner.mat_apply,State.jac,Balance.components,p,
      map_sum,map_smul,smul_eq_mul,mul_comm]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [d,d] at h
  have k : p x = p y := by
    apply c.J.injective
    exact (frame.expand _).symm.trans ((congrArg p h).trans (frame.expand _))
  exact funext fun i => (l i x).symm.trans ((congrArg (frame.l i) k).trans (l i y))

variable (e : Matches T φ z c) (h : G.Carries N c) (u : G.Reads a z) (v : N.Reads b (moveTo φ z))
include e h u v

theorem carries : Channel.carries T a b φ z := by
  constructor
  · change mat (evaluateAt b.m (moveTo φ z)) =
      mat (jacobian φ z) * mat (evaluateAt a.m z) * (mat (jacobian φ z))ᵀ
    have l : evaluateAt a.m z = Balance.co frame G.B := u.matrix
    have r : evaluateAt b.m (moveTo φ z) = Balance.co frame N.B := v.matrix
    rw [l,r,e.first,State.symbol h u v,Bochner.mat_raise]
  intro i
  have k : b.b i (moveTo φ z) = frame.l i N.speed := congrFun v.vector i
  rw [Channel.Law.act,e.principal u,e.advect u,k,← State.speed_eq h u v,map_add]
  ring

theorem morph {D : Set Y} (o : Bootstrap.Interior T α D) (m : z ∈ D)
    (p : ∀ i, Bootstrap.high T α D (φ i)) : Channel.Morph T α a b φ z := by
  obtain ⟨_,_,_,n,_,s⟩ := HeatChange.exists_sheet o p m (by rw [e.first]; exact invertible c)
  exact Channel.forward s n (carries e h u v)

end Ricci5.Weld
