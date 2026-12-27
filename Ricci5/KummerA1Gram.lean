import Ricci5.KummerA1Form

/-! # Partial orthonormal frames indexed by a finite set -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}
variable {s : Finset ι} {j l : ι} {v w : VF ι}


def vector (v : VF ι) (z : Y) : ι → ℝ := fun i => v i z
def column (A : MF ι) (j : ι) : VF ι := fun i => A i j
def measurePair (G : MF ι) (v w : VF ι) : Scalar := fun z => form (mat G z) (vector v z) (vector w z)

structure PartialFrame (D : Set Y) (a : ℝ) (k : ℕ) (G A : MF ι) (s : Finset ι) : Prop where
  reg : RM D a k A
  supported : ∀ i ∉ s, ∀ j ∈ s, ∀ z ∈ D, A i j z = 0
  orth : ∀ z ∈ D, ∀ i ∈ s, ∀ j ∈ s,
    form (mat G z) (vector (column A i) z) (vector (column A j) z) =
      if i=j then 1 else 0

omit [DecidableEq ι] in
theorem RM.pair [OpenD D] (g : RM D a k G) (u : ∀ i, Reg D a k (v i))
    (b : ∀ i, Reg D a k (w i)) : Reg D a k (measurePair G v w) := by
  have h := reg_sum fun i => reg_sum fun j => (u i).mul ((g i j).mul (b j))
  exact h.congr (fun _ _ => (form_eq _ _ _).symm)

def orthogonalPart (G A : MF ι) (s : Finset ι) (l : ι) : VF ι := fun i z =>
  basisV l i - ∑ j ∈ s, measurePair G (column A j) (fun i _ => basisV l i) z * A i j z

theorem PartialFrame.reg_part [OpenD D] (p : PartialFrame D a k G A s)
    (g : RM D a k G) (l i : ι) : Reg D a k (orthogonalPart G A s l i) :=
  (Reg.const _ _ _ (basisV l i)).sub (reg_finset s (fun j _ =>
    (g.pair (fun r => p.reg r j) (fun r => Reg.const _ _ _ (basisV l r))).mul (p.reg i j)))

theorem part_eq (G A : MF ι) (s : Finset ι) (l : ι) (z : Y) :
    vector (orthogonalPart G A s l) z = basisV l -
      ∑ j ∈ s, form (mat G z) (vector (column A j) z) (basisV l) • vector (column A j) z := by
  funext i
  simp [vector,orthogonalPart,measurePair,column,Finset.sum_apply]
  rfl

end Ricci5.Kummer.AxisChart
