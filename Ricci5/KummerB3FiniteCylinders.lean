import Ricci5.KummerB3

/-! # Uniform projection and estimates on cylinders for finitely many periods -/
noncomputable section
open Set MeasureTheory Matrix Filter Topology
namespace Ricci5.Kummer
open Projection Projection.Tensor
variable {Ω X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [CompactSpace X] [OpensMeasurableSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : Central Ω X} {i : ι} {β : κ → ℝ} {p : Axial → Matrix ι κ ℝ}
  {z : Ω → Axial} {c d : Ω → ℝ} {u : Ω → X → Point} {Z : Ω → X → Test}

variable {J : Type*} [Finite J] {g l : Axial → ℝ} {r : J → Axial → ℝ → ℝ}
  {w : Axial → Scales} {R T : ℝ} {S : Set Axial} {idx : J → ι}
  {vec : J → κ → ℝ} {tests : J → Ω → X → Test}
  {b : ∀ j, Strip a H p z (idx j) (vec j) c d u (tests j)}

/-- The same constants work for all selected scalar periods, on both
the original local cylinders and the larger terminal cylinders. -/
theorem b3_finite_cylinders (q : ∀ j, Records (b j) g l (r j)) (t : Terminal)
    (cover : Covers a z S w R t.α) (hR : 0 < R)
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n))) :
    ∃ K ≥ 1, ∃ B ≥ 0, ∀ j,
      let F := defect p (idx j) (vec j) g l (r j)
      (∀ n, costAt a p z (idx j) (vec j) c u (tests j) n = F (z n)) ∧
      (∀ x ∈ S, ParBound (back x (R*(w x).a)) (R*(w x).a) t.α F (K*(w x).rhs)) ∧
      ∀ x : Axial, x.2 < T → ∀ a₀ ≤ (1/2:ℝ),
        (∀ y ∈ back x (a₀*radius T x), y ∈ S ∧ t.At (w y) (radius T y)) →
        ParBound (back (0,0) a₀) 1 t.α (F ∘ zoom x (radius T x))
          (B*(radius T x)^(2*t.m-1+t.β)) := by
  let f (j : J) := defect p (idx j) (vec j) g l (r j)
  have h (j : J) : Big a.z a.rhs (fun n => f j (z n)) :=
    ((b j).estimate low hp hv).congr (q j).consistent
  obtain ⟨K,k,v⟩ := Big.uniform h
  have nk := zero_le_one.trans k
  refine ⟨K,k,t.zoomBound R K,?_,
    fun j => ⟨(q j).consistent,cover.bound (f:=f j) (v j),?_⟩⟩
  · have := t.size_nn nk
    have := t.zoomConst_nn hR nk
    unfold Terminal.zoomBound
    positivity
  intro x ht a₀ ha hd
  apply t.rescaled (w:=w) hR nk ht ha
  intro y hy
  obtain ⟨h₁,h₂⟩ := hd y hy
  exact ⟨hy.1.trans_lt ht,h₂,cover.bound (f:=f j) (v j) y h₁⟩

end Ricci5.Kummer
