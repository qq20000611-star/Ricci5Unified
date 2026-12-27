import Ricci5.KummerB3Connection

/-!
# Two spatial derivatives of a perturbation in the background splitting

Only the order ∇_γ D_z occurs in the input data. Commuting D_z past ∇_γ
in transported coordinates differentiates the two Christoffel terms on
the covariant slots, giving precisely the two terms of `commuted`.
-/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {Ω : Type*} {p : ScaleDomain Ω} {m : Ω → Slice}


structure Field where
  h : Five
  d : D → Five
  dd : I → D → Five
  zz : Five
  dt : Mat
  sym : hᵀ = h
  dsym : ∀ i, (d i)ᵀ = d i
  ddsym : ∀ i j, (dd i j)ᵀ = dd i j
  zzsym : zzᵀ = zz
  scalar : ∀ i j : I, dd i j.succ 0 0 = dd j i.succ 0 0

namespace Field
variable (v w : Field)

def plus : Field where
  h := v.h+w.h
  d i := v.d i+w.d i
  dd i j := v.dd i j+w.dd i j
  zz := v.zz+w.zz
  dt := v.dt+w.dt
  sym := by rw [transpose_add,v.sym,w.sym]
  dsym i := by rw [transpose_add,v.dsym,w.dsym]
  ddsym i j := by rw [transpose_add,v.ddsym,w.ddsym]
  zzsym := by rw [transpose_add,v.zzsym,w.zzsym]
  scalar i j := by rw [Matrix.add_apply,v.scalar,w.scalar,Matrix.add_apply]

def ordered : D → D → Five := Fin.cases (Fin.cases v.zz (fun i => v.dd i 0)) v.dd

def commuted (m : Slice) : D → D → Five :=
  Fin.cases (Fin.cases 0 (fun i => .of fun j k =>
    -∑ l, (m.mixedEnd i j l*v.h l k + m.mixedEnd i k l*v.h j l))) (fun _ _ => 0)

def second (m : Slice) (a b : D) := v.ordered a b + v.commuted m a b

/-- ∇⁰ h and ∇⁰∇⁰ h in terms of the product derivatives. -/
def first (m : Slice) (a : D) : Five := .of fun i j => v.d a i j -
  ∑ k, (m.C a i k*v.h k j + m.C a j k*v.h i k)

def adjustment (m : Slice) (a b : D) : Five := .of fun i j =>
  v.commuted m a b i j -
  ∑ k, (m.dC a b i k*v.h k j + m.dC a b j k*v.h i k +
    m.C b i k*v.d a k j + m.C b j k*v.d a i k +
    m.C a b k*v.first m k i j + m.C a i k*v.first m b k j + m.C a j k*v.first m b i k)

def covariant (m : Slice) (a b : D) := v.ordered a b + v.adjustment m a b

theorem product_rule (m : Slice) (a b i j : D) :
    v.covariant m a b i j =
      v.second m a b i j - ∑ k, (m.dC a b i k*v.h k j + m.C b i k*v.d a k j +
        m.dC a b j k*v.h i k + m.C b j k*v.d a i k) -
      ∑ k, (m.C a b k*v.first m k i j + m.C a i k*v.first m b k j +
        m.C a j k*v.first m b i k) := by
  simp only [covariant,adjustment,of_apply,second,Matrix.add_apply,Finset.sum_add_distrib]
  ring

end Field

structure FieldBound (p : ScaleDomain Ω) (a : Ω → ℝ) (v : Ω → Field) : Prop where
  value : ∀ i j, Est p 0 a (fun x => (v x).h i j)
  first : ∀ k i j, Est p 1 a (fun x => (v x).d k i j)
  second : ∀ k l i j, Est p 2 a (fun x => (v x).dd k l i j)
  axial : ∀ i j, Est p 2 a (fun x => (v x).zz i j)
  time : ∀ i j, Est p 2 a (fun x => (v x).dt i j)

namespace FieldBound
variable {a b : Ω → ℝ} {v w : Ω → Field}
theorem mono (h : FieldBound p a v) (k : ∀ i, a i ≤ b i) : FieldBound p b v where
  value i j := (h.value i j).mono k
  first l i j := (h.first l i j).mono k
  second t l i j := (h.second t l i j).mono k
  axial i j := (h.axial i j).mono k
  time i j := (h.time i j).mono k

theorem add (h : FieldBound p a v) (k : FieldBound p a w) :
    FieldBound p a (fun x => (v x).plus (w x)) where
  value i j := (h.value i j).add (k.value i j)
  first l i j := (h.first l i j).add (k.first l i j)
  second t l i j := (h.second t l i j).add (k.second t l i j)
  axial i j := (h.axial i j).add (k.axial i j)
  time i j := (h.time i j).add (k.time i j)

theorem total (h : FieldBound p p.R v) (k : FieldBound p p.W w) :
    FieldBound p p.H (fun x => (v x).plus (w x)) :=
  (h.mono p.R_H).add (k.mono p.W_H)

theorem ordered (h : FieldBound p a v) (k l i j) :
    Est p 2 a (fun x => (v x).ordered k l i j) := by
  cases k using Fin.cases <;> cases l using Fin.cases <;>
    simp only [Field.ordered, Fin.cases_zero,Fin.cases_succ] <;>
    first | exact h.axial _ _ | exact h.second _ _ _ _

variable (h : FieldBound p p.H v) (g : Background p m)
include h g

theorem commuted (a b i j) : Est p 2 p.rem
    (fun x => (v x).commuted (m x) a b i j) := by
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp only [Field.commuted,Fin.cases_zero,Fin.cases_succ,Matrix.zero_apply,Matrix.of_apply] <;>
    try exact Est.zero p.rem_nn
  rename_i k
  apply Est.neg
  apply Est.finite
  intro l
  exact (first_weight (g.mixed k i l) (h.value l j)).add
    (first_weight (g.mixed k j l) (h.value i l))

theorem covariant_one (a i j) :
    Est p 1 p.H (fun x => (v x).first (m x) a i j) := by
  simp only [Field.first,of_apply]
  apply Est.sub (h.first a i j)
  apply Est.finite
  intro k
  exact (first_small (g.conn a i k) (h.value k j)).add
    (first_small (g.conn a j k) (h.value i k))

theorem adjustment (a b i j) : Est p 2 p.rem
    (fun x => (v x).adjustment (m x) a b i j) := by
  simp only [Field.adjustment,of_apply]
  apply Est.sub (h.commuted g a b i j)
  apply Est.finite
  intro k
  exact ((((((mixed_weight (g.covariant a b i k) (h.value k j)).add
    (mixed_weight (g.covariant a b j k) (h.value i k))).add
    (first_weight (g.conn b i k) (h.first a k j))).add
    (first_weight (g.conn b j k) (h.first a i k))).add
    (first_weight (g.conn a b k) (h.covariant_one g k i j))).add
    (first_weight (g.conn a i k) (h.covariant_one g b k j))).add
    (first_weight (g.conn a j k) (h.covariant_one g b i k))

end FieldBound
end Ricci5.Kummer.Projection.Tensor
