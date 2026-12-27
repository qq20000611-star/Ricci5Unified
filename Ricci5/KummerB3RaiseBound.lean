import Ricci5.KummerB3Phase

/-! # Weights of both derivatives of the dual period tensor -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {Ω : Type*} {p : ScaleDomain Ω} {m : Ω → Slice}

def MatEst (p : ScaleDomain Ω) (n : ℕ) (a : Ω → ℝ) (U : Ω → Mat) :=
  ∀ i j, Est p n a (fun x => U x i j)

namespace MatEst
variable {a b c : Ω → ℝ} {n l : ℕ} {U V : Ω → Mat}

theorem add (h : MatEst p n a U) (k : MatEst p n a V) :
    MatEst p n a (fun x => U x+V x) := fun i j => (h i j).add (k i j)
theorem neg (h : MatEst p n a U) : MatEst p n a (fun x => -U x) := fun i j => (h i j).neg
theorem left (h : MatEst p 0 1 U) (k : MatEst p n a V) :
    MatEst p n a (fun x => U x * V x) := by
  intro i j
  simp only [mul_apply]
  apply Est.finite
  exact fun l => (h i l).left (k l j)

theorem right (h : MatEst p n a U) (k : MatEst p 0 1 V) :
    MatEst p n a (fun x => U x * V x) := by
  intro i j
  simp only [mul_apply]
  apply Est.finite
  exact fun l => (h i l).right (k l j)

theorem mul (h : MatEst p n a U) (k : MatEst p l b V) (e : ∀ x, a x*b x = c x) :
    MatEst p (n+l) c (fun x => U x*V x) := by
  intro i j
  simp only [mul_apply]
  apply Est.finite
  exact fun r => (h i r).mul_le (k r j) fun x => (e x).le

theorem pair (h : MatEst p n a U) (k : MatEst p l b V) (e : ∀ x, a x*b x ≤ c x) :
    Est p (n+l) c (fun x => contract (U x) (V x)) := by
  unfold contract
  apply Est.finite
  intro i
  apply Est.finite
  exact fun j => (h i j).mul_le (k i j) e

end MatEst

def slow (p : ScaleDomain Ω) (x) := (p.phase x)^2
def oneD (p : ScaleDomain Ω) (x) := p.phase x*p.Z x
def twoD (p : ScaleDomain Ω) (x) := (p.phase x)^2*p.Z x

structure TestBound (p : ScaleDomain Ω) (Z : Ω → Test) : Prop where
  base : MatEst p 0 p.Z (fun x => (Z x).Z)
  first : MatEst p 1 (oneD p) (fun x => (Z x).Dz)
  second : MatEst p 2 (twoD p) (fun x => (Z x).Dzz)
  time : MatEst p 2 (twoD p) (fun x => (Z x).Dt)

namespace TestBound
variable {Z : Ω → Test} (g : Background p m) (h : TestBound p Z)

theorem change {n : ℕ} {a : Ω → ℝ} {b Z S V : Ω → Mat}
    (k : MatEst p 0 1 b) (e : MatEst p n a S)
    (f : MatEst p 0 p.Z Z) (r : MatEst p n (fun x => a x*p.Z x) V) :
    MatEst p n (fun x => a x*p.Z x) (fun x => raisedD (b x) (S x) (Z x) (V x)) := by
  have db := ((k.left e).right k).neg
  have u := db.mul f (c := fun x => a x*p.Z x) (fun _ => rfl)
  have v := (k.left f).mul db (c := fun x => a x*p.Z x) (fun _ => mul_comm _ _)
  rw [Nat.zero_add] at v
  exact ((u.add (k.left r)).right k).add v

include g

theorem axialS : MatEst p 1 p.phase (fun x => (m x).S) :=
  fun i j => (g.speed i j).mono p.M_phase
theorem axialR : MatEst p 2 (slow p) (fun x => (m x).dS 0) :=
  fun i j => (g.axial i j).mono p.N_phase

include h

theorem J : MatEst p 0 p.Z (fun x => (Z x).J (m x)) :=
  ((show MatEst p 0 1 _ from g.inverse).left h.base).right g.inverse

theorem Jz : MatEst p 1 (oneD p) (fun x => (Z x).Jz (m x)) :=
  change g.inverse (axialS g) h.base h.first

theorem Jt : MatEst p 2 (twoD p) (fun x => (Z x).Jt (m x)) :=
  change g.inverse g.time h.base h.time

theorem Jzz : MatEst p 2 (twoD p) (fun x => (Z x).Jzz (m x)) := by
  have k : MatEst p 0 1 (fun x => (m x).b) := g.inverse
  have a := axialS g
  have db := ((k.left a).right k).neg
  have sq (x) : p.phase x*p.phase x = slow p x := (sq _).symm
  have dd := ((((db.mul a sq).add (k.left (axialR g))).right k).add
    ((k.left a).mul db sq)).neg
  have r (x) : slow p x*p.Z x = twoD p x := rfl
  have v (x) : p.phase x*oneD p x = twoD p x := by unfold oneD twoD; ring
  have w (x) : oneD p x*p.phase x = twoD p x := (mul_comm _ _).trans (v x)
  have f (x) : p.phase x*p.Z x = oneD p x := rfl
  have h₁ := (dd.mul h.base r).add (db.mul h.first v)
  have h₂ := (db.mul h.first v).add (k.left h.second)
  have h₃ := ((db.mul h.base f).add (k.left h.first)).mul db w
  have h₄ := (k.left h.base).mul dd (fun x => (mul_comm _ _).trans (r x))
  exact (((h₁.add h₂).right k).add h₃).add (h₃.add h₄)

end TestBound
end Ricci5.Kummer.Projection.Tensor
