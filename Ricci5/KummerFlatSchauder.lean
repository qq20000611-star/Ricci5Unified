import Ricci5.KummerSchauderInterior
import Ricci5.KummerConeHodgeKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The inhomogeneous flat divergence and self-duality equations of a real
one-form in four dimensions. Applying the transposed symbol gives the
four divergence equations to which the scalar interior estimate applies. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

def Field.plus (f g : Field) : Field := ⟨fun x => f x+g x,f.smooth.add g.smooth⟩
def Field.minus (f g : Field) : Field := ⟨fun x => f x-g x,f.smooth.sub g.smooth⟩
def Field.negative (f : Field) : Field := ⟨fun x => -f x,f.smooth.neg⟩

theorem Field.d_plus (f g : Field) (i : I) (x : E) :
    ((f.plus g).d i) x=f.d i x+g.d i x := by
  change fderiv ℝ (fun y => f y+g y) x (Pi.single i 1)=_
  rw [fderiv_fun_add (f.diff x) (g.diff x)]; rfl

theorem Field.d_minus (f g : Field) (i : I) (x : E) :
    ((f.minus g).d i) x=f.d i x-g.d i x := by
  change fderiv ℝ (fun y => f y-g y) x (Pi.single i 1)=_
  rw [fderiv_fun_sub (f.diff x) (g.diff x)]; rfl

theorem Field.d_negative (f : Field) (i : I) (x : E) :
    (f.negative.d i) x= -f.d i x := by
  change fderiv ℝ (fun y => -f y) x (Pi.single i 1)=_
  rw [fderiv_fun_neg]; rfl

def hodgeRow (u : I → Field) : I → Field :=
  let p (i j : I) := (u j).d i
  ![(((p 0 0).plus (p 1 1)).plus (p 2 2)).plus (p 3 3),
    (((p 0 1).minus (p 1 0)).plus (p 2 3)).minus (p 3 2),
    (((p 0 2).minus (p 2 0)).plus (p 3 1)).minus (p 1 3),
    (((p 0 3).minus (p 3 0)).plus (p 1 2)).minus (p 2 1)]

theorem hodgeRow_eq (u : I → Field) (r : I) (x : E) :
    hodgeRow u r x=FlatCone.rows (fun i j => (u j).d i x) r := by fin_cases r <;> rfl

def transposeRow (v : I → Field) : I → I → Field :=
  ![![v 0,(v 1).negative,(v 2).negative,(v 3).negative],
    ![v 1,v 0,(v 3).negative,v 2],
    ![v 2,v 3,v 0,(v 1).negative],
    ![v 3,(v 2).negative,v 1,v 0]]

theorem hodge_poisson (u : I → Field) (j : I) :
    PoissonDiv (u j) (transposeRow (hodgeRow u) j) := by
  intro x
  have hs (a b c : I) := (u c).d_comm a b x
  simp only [Fin.sum_univ_four]
  fin_cases j <;>
    simp [transposeRow,hodgeRow,Field.d_plus,Field.d_minus,Field.d_negative,
      hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 1 3,hs 2 3] <;> ring

private theorem holder_neg {f : Field} {S : Set E} {α J : ℝ} (h : HolderOn f S α J) :
    HolderOn f.negative S α J := by
  intro x hx y hy
  change abs (-(f x)- -(f y))≤_
  rw [neg_sub_neg,abs_sub_comm]
  exact h x hx y hy

private theorem holder_transpose {v : I → Field} {S : Set E} {α J : ℝ}
    (h : ∀ r, HolderOn (v r) S α J) (j i : I) :
    HolderOn (transposeRow v j i) S α J := by
  fin_cases j <;> fin_cases i <;> first | exact h _ | exact holder_neg (h _)

/-- The same C(α) works for every centre and every smooth real one-form. -/
theorem interior_hodge {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : I → Field) (o : E) {U J : ℝ}, 0≤U → 0≤J →
      (∀ j x, x∈closedBall o 3 → |u j x|≤U) →
      (∀ r, HolderOn (hodgeRow u r) (closedBall o 3) α J) →
      ∀ j i, (∀ x∈closedBall o (1/2), |(u j).d i x|≤C*(U+J)) ∧
        HolderOn ((u j).d i) (closedBall o (1/2)) α (C*(U+J)) := by
  obtain ⟨C,hC,h⟩ := interior_poisson ha ha'
  refine ⟨C,hC,?_⟩
  intro u o U J hU hJ hu hr j i
  exact h (u j) (transposeRow (hodgeRow u) j) o hU hJ (hodge_poisson u j) (hu j) (holder_transpose hr j) i

end Ricci5.Kummer.Schauder
